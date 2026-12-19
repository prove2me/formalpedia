-- Prove2me | solution 1 for CompOT.NotHilbertian.prop_8_2_centering
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-18T23:39:50.994152+00:00
-- url     : https://prove2.me/submissions/78d64222-d542-4d3b-a92b-b52e99904e28

import Mathlib
import Definitions.hex_23.hex_0c.Def_WassersteinDRO_Duality_wassersteinDistance
import Definitions.hex_c4.hex_93.Def_CompOT_NotHilbertian_Defs

namespace CompOTCentering

open Matrix
open CompOT.NotHilbertian

variable {n : ℕ}

/-! ### The centering matrix acting on vectors -/

/-- `(J v) i = v i - (1/n) ∑ j, v j`. -/
lemma centering_mulVec (v : Fin n → ℝ) (i : Fin n) :
    (centering n *ᵥ v) i = v i - (1 / (n : ℝ)) * ∑ j, v j := by
  classical
  simp only [centering, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul, mul_one, sub_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.mul_sum]

/-- `J` is symmetric. -/
lemma centering_transpose : (centering n)ᵀ = centering n := by
  classical
  ext i j
  simp [centering, Matrix.transpose_apply, Matrix.one_apply, eq_comm]

/-- On zero-sum vectors `J` acts as the identity. -/
lemma centering_mulVec_of_sum_zero {r : Fin n → ℝ} (hr : ∑ i, r i = 0) :
    centering n *ᵥ r = r := by
  funext i
  rw [centering_mulVec, hr, mul_zero, sub_zero]

/-- Every vector in the range of `J` has zero coordinate sum. -/
lemma sum_centering_mulVec (v : Fin n → ℝ) : ∑ i, (centering n *ᵥ v) i = 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have : ∑ i, (centering n *ᵥ v) i
        = (∑ i, v i) - (n : ℝ) * ((1 / (n : ℝ)) * ∑ j, v j) := by
      simp only [centering_mulVec, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [this, ← mul_assoc, mul_one_div, div_self hn', one_mul, sub_self]

/-! ### The quadratic form of `J M J` -/

/-- `r ⬝ (J M J) r = (J r) ⬝ M (J r)`: the form of the centered matrix is the form of `M`
evaluated on the centered vector. -/
lemma quad_centering (M : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) :
    r ⬝ᵥ ((centering n * M * centering n) *ᵥ r)
      = (centering n *ᵥ r) ⬝ᵥ (M *ᵥ (centering n *ᵥ r)) := by
  have h1 : (centering n * M * centering n) *ᵥ r
      = centering n *ᵥ (M *ᵥ (centering n *ᵥ r)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, Matrix.dotProduct_mulVec]
  congr 1
  rw [← centering_transpose, Matrix.vecMul_transpose, centering_transpose]

/-! ### Nonpositive spectrum means a nonpositive form -/

/-- If a real symmetric matrix has no positive eigenvalue, its quadratic form is nonpositive. -/
lemma quad_nonpos_of_no_pos_eigenvalue {N : Matrix (Fin n) (Fin n) ℝ} (hN : N.IsHermitian)
    (h : ∀ i, ¬ (0 < hN.eigenvalues i)) (r : Fin n → ℝ) : r ⬝ᵥ (N *ᵥ r) ≤ 0 := by
  have hneg : (-N).PosSemidef := by
    refine Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mpr ⟨hN.neg, ?_⟩
    intro x hx
    have hx' : -x ∈ spectrum ℝ N := by
      have h0 : x ∈ -spectrum ℝ N := by rw [spectrum.neg_eq]; exact hx
      simpa [Set.mem_neg] using h0
    rw [hN.spectrum_real_eq_range_eigenvalues] at hx'
    obtain ⟨i, hi⟩ := hx'
    have hle := not_lt.mp (h i)
    simp only [Set.mem_setOf_eq]
    linarith [hi ▸ hle]
  have hps := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hneg).2 r
  have hne : r ⬝ᵥ ((-N) *ᵥ r) = -(r ⬝ᵥ (N *ᵥ r)) := by
    simp [Matrix.neg_mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
  rw [star_trivial, hne] at hps
  linarith

/-! ### Proposition 8.2's centering step -/

theorem prop_8_2_centering' (M : Matrix (Fin n) (Fin n) ℝ)
    (hH : (centering n * M * centering n).IsHermitian) :
    (¬ ∀ r : Fin n → ℝ, ∑ i, r i = 0 → r ⬝ᵥ (M *ᵥ r) ≤ 0) ↔ ∃ i, 0 < hH.eigenvalues i := by
  constructor
  · -- a zero-sum vector with positive form forces a positive eigenvalue
    intro hfail
    by_contra hno
    push Not at hno
    refine hfail ?_
    intro r hr
    have hq := quad_centering M r
    rw [centering_mulVec_of_sum_zero hr] at hq
    have hle := quad_nonpos_of_no_pos_eigenvalue hH (fun i => not_lt.mpr (hno i)) r
    linarith [hq ▸ hle]
  · -- a positive eigenvalue gives such a vector, namely the centered eigenvector
    rintro ⟨i, hi⟩
    intro hall
    set v : Fin n → ℝ := (hH.eigenvectorBasis i).ofLp with hv
    have hvv : v ⬝ᵥ v = 1 := by
      have hnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have hin : (inner ℝ (hH.eigenvectorBasis i) (hH.eigenvectorBasis i) : ℝ) = 1 := by
        rw [real_inner_self_eq_norm_sq, hnorm]; norm_num
      rw [PiLp.inner_apply] at hin
      simpa [hv, dotProduct, RCLike.inner_apply, conj_trivial, pow_two] using hin
    have hquad : v ⬝ᵥ ((centering n * M * centering n) *ᵥ v) = hH.eigenvalues i := by
      rw [hH.mulVec_eigenvectorBasis i, ← hv]
      have : v ⬝ᵥ (hH.eigenvalues i • v) = hH.eigenvalues i * (v ⬝ᵥ v) := by
        simp [dotProduct, Finset.mul_sum, mul_left_comm]
      rw [this, hvv, mul_one]
    have hr := hall (centering n *ᵥ v) (sum_centering_mulVec v)
    rw [← quad_centering M v, hquad] at hr
    exact absurd hi (not_lt.mpr hr)

end CompOTCentering

open Matrix in
theorem solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hH : (CompOT.NotHilbertian.centering n * M * CompOT.NotHilbertian.centering n).IsHermitian) :
    (¬ ∀ r : Fin n → ℝ, ∑ i, r i = 0 → r ⬝ᵥ (M *ᵥ r) ≤ 0) ↔ ∃ i, 0 < hH.eigenvalues i :=
  CompOTCentering.prop_8_2_centering' M hH
