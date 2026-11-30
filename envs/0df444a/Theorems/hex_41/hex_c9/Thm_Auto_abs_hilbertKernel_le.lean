-- Prove2me | Theorems.hex_41.hex_c9.Thm_Auto_abs_hilbertKernel_le
-- name    : Auto.abs_hilbertKernel_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:59:27.968133+00:00
-- url     : https://prove2.me/theorems/41c9be40-76bc-5dc3-bb43-5c106f5ea1a0
-- title:
--   Auto: abs hilbert Kernel le
-- statement:
--   Crude bound: `|K(θ)| ≤ 2 N`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L220-L228
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L220-L228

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

theorem Auto.abs_hilbertKernel_le (N : ℕ) (θ : ℝ) : |hilbertKernel N θ| ≤ 2 * N := by sorry
