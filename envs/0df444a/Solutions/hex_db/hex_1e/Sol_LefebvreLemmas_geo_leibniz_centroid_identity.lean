-- Prove2me | solution 1 for LefebvreLemmas.geo_leibniz_centroid_identity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:01:09.926115+00:00
-- url     : https://prove2.me/submissions/5a8df021-0c13-4ec1-861a-5c33c8732c8a

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u v
theorem solution {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type v} [Fintype ι] [Nonempty ι] (p : ι → E) (x : E) :
    ∑ i, ‖x - p i‖ ^ 2 =
      (Fintype.card ι : ℝ) * ‖x - (Fintype.card ι : ℝ)⁻¹ • ∑ i, p i‖ ^ 2 +
        ∑ i, ‖p i - (Fintype.card ι : ℝ)⁻¹ • ∑ i, p i‖ ^ 2 := by
  classical
  let g := (Fintype.card ι : ℝ)⁻¹ • ∑ j, p j
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ i, (p i - g) = 0 := by
    simp [Finset.sum_sub_distrib, g, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn]
  have H (z : E) : ∑ i, ‖z - p i‖ ^ 2 = (Fintype.card ι : ℝ) * ‖z - g‖ ^ 2 + ∑ i, ‖p i - g‖ ^ 2 := by
    have he (i : ι) : z - p i = (z - g) - (p i - g) := by abel
    have ht (i : ι) : ‖z - p i‖ ^ 2 = ‖z - g‖ ^ 2 - 2 * ⟪z - g, p i - g⟫ + ‖p i - g‖ ^ 2 := by rw [he i, norm_sub_sq_real]
    simp_rw [ht]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← inner_sum, hsum, inner_zero_right, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact H x
