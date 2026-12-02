-- Prove2me | solution 1 for UnitaryProducts.Corrector.centerCoeff_le_frameCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:09:00.951122+00:00
-- url     : https://prove2.me/submissions/1e7e5d02-5439-414a-b4b1-6448a45e0d10

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution (n : ℕ) : centerCoeff n ≤ frameCoeff n := by
  unfold centerCoeff
  exact mul_le_of_le_one_left (frameCoeff_nonneg n) (sub_le_self _ (by positivity))
end UnitaryProducts.Corrector
