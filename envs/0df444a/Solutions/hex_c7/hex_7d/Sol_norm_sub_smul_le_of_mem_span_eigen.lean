-- Prove2me | solution 1 for norm_sub_smul_le_of_mem_span_eigen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:22:37.875056+00:00
-- url     : https://prove2.me/submissions/c613d71e-371c-4d5d-b0ec-27e4310b8df8

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {ι : Type*} [Fintype ι] {v : ι → E}
    (hv : Orthonormal ℂ v) (T : E →L[ℂ] E) (z : ι → ℂ) (hTv : ∀ i, T (v i) = z i • v i) (c : ℂ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ‖z i - c‖ ≤ M) {y : E}
    (hy : y ∈ Submodule.span ℂ (Set.range v)) : ‖(T - c • 1) y‖ ≤ M * ‖y‖ := by
  classical
  have hnorm : ∀ l : ι → ℂ, ‖∑ i, l i • v i‖ ^ 2 = ∑ i, ‖l i‖ ^ 2 := by
    intro l
    have h := hv.inner_sum l l Finset.univ
    rw [@norm_sq_eq_re_inner ℂ, h, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.conj_mul]
    norm_cast
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
  have hT : (T - c • 1) (∑ i, a i • v i) = ∑ i, (a i * (z i - c)) • v i := by
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hTv, smul_smul, sub_smul, mul_sub, smul_sub]
  rw [hT]
  have h1 := hnorm (fun i => a i * (z i - c))
  have h2 := hnorm a
  have h3 : ∑ i, ‖a i * (z i - c)‖ ^ 2 ≤ M ^ 2 * ∑ i, ‖a i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM i) 2) (by positivity)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [h1, mul_pow, h2]
  exact h3
