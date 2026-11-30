-- Prove2me | Theorems.hex_48.hex_57.Thm_Auto_interchange_right
-- name    : Auto.interchange_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:42:27.847396+00:00
-- url     : https://prove2.me/theorems/48570496-4ddf-543d-a3d6-7ce7336b6eea
-- title:
--   Auto: interchange right
-- statement:
--   **Second side of the interchange**: integrate the `x`-integral against the kernel.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1628-L1657
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1628-L1657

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

theorem Auto.interchange_right {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) :
    (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ∫ x, sqFun f x ^ 2 * ‖phaseSum f θ x‖ ^ 2 ∂μ)
      = ∑ n : Fin N, ∑ n' : Fin N,
          (kernelMoment N ((n : ℤ) - (n' : ℤ)) * bilinC μ f n n').re := by sorry
