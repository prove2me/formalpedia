-- Prove2me | Theorems.hex_1b.hex_ee.Thm_Auto_continuous_kernel_term
-- name    : Auto.continuous_kernel_term
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:54:56.861392+00:00
-- url     : https://prove2.me/theorems/1beeda2a-1fa0-5eb3-afa7-21f57f30d11e
-- title:
--   Auto: continuous kernel term
-- statement:
--   The Auto construction uses the continuous kernel term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2118-L2123
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L2118-L2123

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
omit [MeasurableSpace α]

theorem Auto.continuous_kernel_term {N : ℕ} (f : Fin N → α → ℂ) (x : α) (i j : Fin N) :
    Continuous fun θ : ℝ ↦ hilbertKernel N θ * (-(((i : ℤ) - (j : ℤ)).sign : ℝ) *
      (eZ ((i : ℤ) - (j : ℤ)) θ *
        (((bigH f x : ℝ) : ℂ) * (f i x * conj (f j x)))).im) := by sorry
