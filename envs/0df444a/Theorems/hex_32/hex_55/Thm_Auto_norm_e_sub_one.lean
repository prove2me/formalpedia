-- Prove2me | Theorems.hex_32.hex_55.Thm_Auto_norm_e_sub_one
-- name    : Auto.norm_e_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:01:43.562407+00:00
-- url     : https://prove2.me/theorems/32553e69-571a-56eb-89c2-0f4dff01a3e4
-- title:
--   Auto: norm e sub one
-- statement:
--   `‖e θ - 1‖ = 2 |sin(π θ)|`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L231-L246
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L231-L246

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate

theorem Auto.norm_e_sub_one (θ : ℝ) : ‖e θ - 1‖ = 2 * |Real.sin (π * θ)| := by sorry
