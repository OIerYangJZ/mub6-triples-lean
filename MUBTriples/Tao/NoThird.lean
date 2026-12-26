/-
SPDX-License-Identifier: MIT
Copyright (c) 2026 Natsuki Yamaguchi
Copull | https://copull.ai | https://github.com/copull-ai/proofs
-/
import MUBTriples.Assembly
import MUBTriples.Tao.Core

/-!
# No third basis for Tao's orbit

`taoNoThird` has precisely the type of the third field of `TripleCertificate`.
`TripleCertificate.ofCoverAndClassification` therefore needs only (H1) and (H2).

First use `equivalent_step` to change the first transition to a representative
`taoMatrix z`. The phase `z` can be either primitive cubic root. Taking the
signed square root `2 * z.im` of 3 in the ordered-field proof treats both
choices at once. The columns of the unscaled third matrix have squared entry
modulus 1 and squared inner product 6 with every column of `taoMatrix z`.
Two of them would have to be orthogonal, contradicting the finite obstruction.
-/

open Matrix Hadamard6

namespace MUBTriples
namespace TaoBridge

open TaoS6Mub

noncomputable section

private theorem phase_re {z : ℂ} (hz : IsPrimitiveCubicPhase z) :
    z.re = -(1 / 2) := by
  have e : star z + z + 1 = 0 := by
    rw [primitiveCubicPhase_star hz]
    exact hz.2
  have h := congrArg Complex.re e
  simp at h
  linarith

/-- The order on the reals and a signed radical determined by the phase. -/
private def radicals (z : ℂ) (hz : IsPrimitiveCubicPhase z) : OrderedRadField ℝ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  s3 := 2 * z.im
  s15 := Real.sqrt 15
  Pos := (0 < ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  mul_inv := fun h => mul_inv_cancel₀ h
  s3_sq := by
    have hu := hz.1
    rw [Complex.normSq_apply, phase_re hz] at hu
    change 2 * z.im * (2 * z.im) = (1 + 1) + 1
    nlinarith
  s15_sq := by
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num [ringNat]
  pos_one := zero_lt_one
  not_pos_zero := lt_irrefl 0
  pos_add := fun ha hb => add_pos ha hb
  pos_mul := fun ha hb => mul_pos ha hb
  pos_sq := fun h => mul_self_pos.mpr h
  eq_zero_or_ne := fun x => eq_or_ne x 0

private def pair (w : ℂ) : ComplexOver ℝ := ⟨w.re, w.im⟩

private def index : Fin6 → I6
  | .f0 => .inl 0
  | .f1 => .inl 1
  | .f2 => .inl 2
  | .f3 => .inr 0
  | .f4 => .inr 1
  | .f5 => .inr 2

private def column (A : Hadamard6.Mat6) (j : I6) : Vec6 (ComplexOver ℝ) :=
  ⟨pair (A (.inl 0) j), pair (A (.inl 1) j), pair (A (.inl 2) j),
   pair (A (.inr 0) j), pair (A (.inr 1) j), pair (A (.inr 2) j)⟩

variable {z : ℂ}

/-- All 36 entries agree in the block order `inl 0,…,inr 2`. -/
private theorem tao_column (hz : IsPrimitiveCubicPhase z) (j : Fin6) :
    matCol6 (taoS6C (radicals z hz)) j = column (taoMatrix z) (index j) := by
  let F := radicals z hz
  have e1 : embedZov F zovOne = pair 1 := by rw [embedZov_zovOne]; rfl
  have ez : embedZov F zovW = pair z := by
    rw [embedZov_zovW]
    apply cExt
    · change (-1 : ℝ) * (1 + 1)⁻¹ = z.re
      rw [phase_re hz]
      norm_num
    · change 2 * z.im * (1 + 1)⁻¹ = z.im
      ring
  have ez2 : embedZov F zovW2 = pair (z ^ 2) := by
    rw [embedZov_zovW2, ← primitiveCubicPhase_star hz]
    apply cExt
    · change (-1 : ℝ) * (1 + 1)⁻¹ = z.re
      rw [phase_re hz]
      norm_num
    · change -(2 * z.im) * (1 + 1)⁻¹ = -z.im
      ring
  change matCol6 (taoS6C F) j = _
  cases j <;> simp only [matCol6, taoS6C, embedMat6, taoS6, embedVec6, e1, ez, ez2] <;> rfl

/-- The inner product conjugates the first column and uses no scaling. -/
private theorem inner_eq (hz : IsPrimitiveCubicPhase z) (A B : Hadamard6.Mat6) (i j : I6) :
    inner6 (complexOps (radicals z hz)) (column A i) (column B j) =
      pair ((Aᴴ * B) i j) := by
  let F := radicals z hz
  have ha (a b : ℂ) : pair (a + b) = cAdd F (pair a) (pair b) := rfl
  have hm (a b : ℂ) : pair (a * b) = cMul F (pair a) (pair b) := by
    apply cExt
    · change (a * b).re = a.re * b.re + -(a.im * b.im)
      rw [Complex.mul_re, sub_eq_add_neg]
    · rfl
  have hs (a : ℂ) : pair (star a) = cConj F (pair a) := rfl
  rw [inner6_eq_sum6C, sum6C, cZero_add, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Fin.sum_univ_three, Matrix.conjTranspose_apply, ← add_assoc, ha, hm, hs]
  rfl

private theorem column_unbiased (hz : IsPrimitiveCubicPhase z) {K : Hadamard6.Mat6}
    (hu : EntrywiseUnit K)
    (hx : ∀ i j, Complex.normSq (((taoMatrix z)ᴴ * K) i j) = 6) (j : I6) :
    let F := radicals z hz
    IsUnbiasedToPair (complexOps F) (taoS6C F)
      (cReal F F.one) (cReal F (F.mul (rNat F 6) F.one)) (column K j) := by
  let F := radicals z hz
  have hn (a : ℂ) : normSqElem (complexOps F) (pair a) = cReal F (Complex.normSq a) := by
    rw [cNormSq_eq_elem]
    rfl
  have hentry (i : I6) :
      normSqElem (complexOps F) (pair (K i j)) = cReal F F.one := by
    rw [hn, hu i j]
    rfl
  have hinner (i : Fin6) :
      normSqElem (complexOps F)
        (inner6 (complexOps F) (matCol6 (taoS6C F) i) (column K j)) =
        cReal F (F.mul (rNat F 6) F.one) := by
    rw [tao_column hz, inner_eq hz, hn, hx]
    change cReal F 6 = cReal F ((((((1 + 1) + 1) + 1) + 1) + 1) * 1)
    norm_num
  exact ⟨⟨hentry (.inl 0), hentry (.inl 1), hentry (.inl 2),
          hentry (.inr 0), hentry (.inr 1), hentry (.inr 2)⟩,
         hinner .f0, hinner .f1, hinner .f2, hinner .f3, hinner .f4, hinner .f5⟩

private theorem no_third (hz : IsPrimitiveCubicPhase z) (K : Hadamard6.Mat6) :
    ¬ IsMUBTriple (std (taoMatrix z) K) := by
  intro h
  obtain ⟨_, hK, hcross⟩ := (isMUBTriple_std_iff _ _).mp h
  have hk : (s6 • K)ᴴ * (s6 • K) = 1 := (h.1 2).2
  rw [conjTranspose_smul, s6_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul, s6_mul_s6] at hk
  have entry := congrArg (fun A : Hadamard6.Mat6 => A (.inl 0) (.inl 1)) hk
  have orth : (Kᴴ * K) (.inl 0) (.inl 1) = 0 := by
    simpa [Matrix.smul_apply, Matrix.one_apply] using entry
  let F := radicals z hz
  apply h3_tao_orbit_no_orthogonal_pair F (taoS6C_in_orbit F) F.pos_one
    (column_unbiased hz hK.1 hcross (.inl 0)) (column_unbiased hz hK.1 hcross (.inl 1))
  change inner6 (complexOps F) (column K (.inl 0)) (column K (.inl 1)) = cZero F
  rw [inner_eq hz, orth]
  rfl

end

end TaoBridge

/-- Hypothesis (H3) of `TripleCertificate`, for either primitive cubic phase. -/
theorem taoNoThird : ∀ H, IsTaoOrbit H → ∀ K, ¬ IsMUBTriple (std H K) := by
  rintro H ⟨z, hz, he⟩ K h
  obtain ⟨K', hE, _⟩ := equivalent_step (K := K) he
  exact TaoBridge.no_third hz K' (isMUBTriple_of_tripleEquiv hE h)

/-- Construct the existing certificate using just its cover and classification hypotheses. -/
theorem TripleCertificate.ofCoverAndClassification {ι : Type}
    {piece : ι → Set Mat6} {ordering : ι → Prop}
    (covered : ∀ H, Hadamard6.IsHadamard H → ¬ IsTaoOrbit H →
      ∃ p G H', InGamma H G ∧ H' ∈ piece p ∧ Equivalent G H')
    (classified : ∀ p, ∀ H ∈ piece p, ∀ K, IsMUBTriple (std H K) →
      (ordering p → MinTransition H K) → HasOrder3Symmetry (std H K)) :
    TripleCertificate piece ordering :=
  ⟨covered, classified, MUBTriples.taoNoThird⟩

end MUBTriples
