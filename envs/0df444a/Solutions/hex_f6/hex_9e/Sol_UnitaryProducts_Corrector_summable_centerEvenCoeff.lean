-- Prove2me | solution 1 for UnitaryProducts.Corrector.summable_centerEvenCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:07:53.319497+00:00
-- url     : https://prove2.me/submissions/237356a4-924c-46e3-9398-49d9e9443479

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_74.hex_8a.Thm_UnitaryProducts_Corrector_summable_frameEvenCoeff

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution (k : ℕ) :
    Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m *
      (2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2))) :=
  (summable_frameEvenCoeff k).alternating
end UnitaryProducts.Corrector
