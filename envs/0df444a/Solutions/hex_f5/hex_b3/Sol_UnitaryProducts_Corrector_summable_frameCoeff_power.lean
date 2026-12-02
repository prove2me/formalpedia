-- Prove2me | solution 1 for UnitaryProducts.Corrector.summable_frameCoeff_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:09:46.38216+00:00
-- url     : https://prove2.me/submissions/aa7e71e4-0dce-446f-88e8-b29a3adfb8cd

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_3f.hex_5f.Thm_UnitaryProducts_Corrector_frameCoeff_even
public import Theorems.hex_b4.hex_5d.Thm_UnitaryProducts_Corrector_frameCoeff_odd
public import Theorems.hex_fe.hex_0a.Thm_UnitaryProducts_Corrector_summable_frameEvenCoeff_power

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    Summable (fun n : ℕ ↦ frameCoeff n * x ^ n) := by
  apply Summable.even_add_odd
  · simpa only [frameCoeff_even] using summable_frameEvenCoeff_power hx
  · simp only [frameCoeff_odd, zero_mul, summable_zero]
end UnitaryProducts.Corrector
