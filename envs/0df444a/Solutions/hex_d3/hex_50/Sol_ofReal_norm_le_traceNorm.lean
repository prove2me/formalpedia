-- Prove2me | solution 1 for ofReal_norm_le_traceNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:28.55513+00:00
-- url     : https://prove2.me/submissions/66d042ef-c02d-4595-ade8-0f627461ccdd

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_b2.hex_4f.Thm_enorm_inner_le_traceNorm
public import Theorems.hex_e7.hex_61.Thm_norm_real_inv_norm_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution (T : E →L[ℂ] E) : ENNReal.ofReal ‖T‖ ≤ traceNorm T := by
  by_cases htop : traceNorm T = ⊤
  · simp [htop]
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal (T.opNorm_le_bound ENNReal.toReal_nonneg fun v => ?_)
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  set v' := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hv'def
  have hv' : ‖v'‖ = 1 := norm_real_inv_norm_smul hv
  have key : ‖T v'‖ ≤ (traceNorm T).toReal := by
    rcases eq_or_ne (T v') 0 with h | h
    · rw [h, norm_zero]; exact ENNReal.toReal_nonneg
    have hu := norm_real_inv_norm_smul h
    have h1 := enorm_inner_le_traceNorm T hu hv'
    have h2 : ‖⟪((‖T v'‖⁻¹ : ℝ) : ℂ) • T v', T v'⟫_ℂ‖ = ‖T v'‖ := by
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp
      field_simp
    rw [← ofReal_norm_eq_enorm, h2] at h1
    exact (ENNReal.ofReal_le_iff_le_toReal htop).1 h1
  have hTv : T v = ((‖v‖ : ℝ) : ℂ) • T v' := by
    rw [hv'def, map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv),
      Complex.ofReal_one, one_smul]
  rw [hTv, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right key (norm_nonneg _)
