-- Prove2me | Theorems.hex_20.hex_4c.Thm_Auto_integral_normSq_mul_normSq_signedSum_le
-- name    : Auto.integral_normSq_mul_normSq_signedSum_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:11:36.116461+00:00
-- url     : https://prove2.me/theorems/204c76f2-5f02-57cc-b745-51a607ccf0ce
-- title:
--   Auto: integral norm Sq mul norm Sq signed Sum le
-- statement:
--   Under (2.9) the mixed terms drop out.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2754-L2806
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2754-L2806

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
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two

theorem Auto.integral_normSq_mul_normSq_signedSum_le {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (h29 : ExtraCancellation μ f) (i : Fin N) :
    (∫ x, ‖f i x‖ ^ 2 * ‖signedSum f i x‖ ^ 2 ∂μ)
      ≤ ∑ j : Fin N, ∫ x, ‖f i x‖ ^ 2 * ‖f j x‖ ^ 2 ∂μ := by sorry
