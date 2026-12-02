-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameCoeff_power_eq_partialFractions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:19:08.849294+00:00
-- url     : https://prove2.me/submissions/c74376d2-1417-48e3-a7a5-925dcdc854e2

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_3f.hex_5f.Thm_UnitaryProducts_Corrector_frameCoeff_even
public import Theorems.hex_b4.hex_5d.Thm_UnitaryProducts_Corrector_frameCoeff_odd
public import Theorems.hex_fe.hex_0a.Thm_UnitaryProducts_Corrector_summable_frameEvenCoeff_power
public import Theorems.hex_ce.hex_40.Thm_UnitaryProducts_Corrector_frameEvenCoeff_power_eq_partialFractions

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
set_option maxHeartbeats 800000
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    (∑' n : ℕ, frameCoeff n * x ^ n) =
      ∑' m : ℕ, 2 / ((2 * π * (m + 1 : ℝ)) ^ 2 - x ^ 2) := by
  have he : Summable (fun k : ℕ ↦ frameCoeff (2 * k) * x ^ (2 * k)) := by
    simpa only [frameCoeff_even] using summable_frameEvenCoeff_power hx
  have ho : Summable (fun k : ℕ ↦ frameCoeff (2 * k + 1) * x ^ (2 * k + 1)) := by
    simp only [frameCoeff_odd, zero_mul, summable_zero]
  have hsplit := tsum_even_add_odd (f := fun n : ℕ ↦ frameCoeff n * x ^ n) he ho
  simp only [frameCoeff_even, frameCoeff_odd, zero_mul, tsum_zero, add_zero] at hsplit
  exact hsplit.symm.trans (frameEvenCoeff_power_eq_partialFractions hx)
end UnitaryProducts.Corrector
