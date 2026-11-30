-- Prove2me | solution 1 for ColomboGeneralK2.Odd.splitDet_volterra_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:46:39.156425+00:00
-- url     : https://prove2.me/submissions/caabe0a4-1eab-4d0b-a540-2eff86ee5bef

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Theorems.hex_c2.hex_40.Thm_ColomboGeneralK2_Odd_integral_labelledVolterraDet
import Theorems.hex_17.hex_8d.Thm_ColomboGeneralK2_Odd_integral_labelled_eq_ordered_volterra

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real) :
    splitDet (q + 1) x s u =
      (q + 1 : Real) ^ (2 * m) *
        ∫ z in orderedChamber m ×ˢ orderedChamber m,
          volterraIntegrand q x s u z
          ∂((tupleVolume m).prod (tupleVolume m)) := by
  have hordered := integral_labelled_eq_ordered_volterra q x s u
  have hlabelled := integral_labelledVolterraDet q x s u
  have hI :
      (∫ z in orderedChamber m ×ˢ orderedChamber m,
          volterraIntegrand q x s u z
          ∂((tupleVolume m).prod (tupleVolume m))) =
        ((q + 1 : Real)⁻¹) ^ (2 * m) * splitDet (q + 1) x s u :=
    hordered.symm.trans hlabelled
  rw [hI]
  rw [← mul_assoc, ← mul_pow]
  have hc : (q + 1 : Real) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ hc, one_pow, one_mul]
end ColomboGeneralK2.Odd
