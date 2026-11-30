-- Prove2me | Theorems.hex_11.hex_d3.Thm_Auto_interchange
-- name    : Auto.interchange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:43:15.316527+00:00
-- url     : https://prove2.me/theorems/11d39ee6-c292-57b7-ab89-4b95301acb41
-- title:
--   Auto: interchange
-- statement:
--   **The interchange.** No Fubini is used, so `μ` need not be sigma-finite.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1660-L1666
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1660-L1666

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

theorem Auto.interchange {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    (∫ x, sqFun f x ^ 2 *
        (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) ∂μ)
      = ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| *
          ∫ x, sqFun f x ^ 2 * ‖phaseSum f θ x‖ ^ 2 ∂μ := by sorry
