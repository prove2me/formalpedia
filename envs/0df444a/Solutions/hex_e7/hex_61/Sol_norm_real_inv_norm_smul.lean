-- Prove2me | solution 1 for norm_real_inv_norm_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:01:12.834209+00:00
-- url     : https://prove2.me/submissions/9ae5528b-35ae-46e3-b0c9-afb1c1474205

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution {x : E} (hx : x ≠ 0) : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
