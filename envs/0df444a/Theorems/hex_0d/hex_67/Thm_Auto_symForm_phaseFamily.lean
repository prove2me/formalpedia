-- Prove2me | Theorems.hex_0d.hex_67.Thm_Auto_symForm_phaseFamily
-- name    : Auto.symForm_phaseFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:58:08.00314+00:00
-- url     : https://prove2.me/theorems/0d67c543-8ef3-5a38-8011-a97077abda97
-- title:
--   Auto: sym Form phase Family
-- statement:
--   The symmetric form of the phase-changed family, in signed form.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1881-L1905
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/CDW.lean#L1881-L1905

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

theorem Auto.symForm_phaseFamily {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (i j : Fin N) (x : α) :
    symForm (phaseFamily f θ) i j x
      = -(((i : ℤ) - (j : ℤ)).sign : ℝ)
          * (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im := by sorry
