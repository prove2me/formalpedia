-- Prove2me | Theorems.hex_17.hex_8d.Thm_ColomboGeneralK2_Odd_integral_labelled_eq_ordered_volterra
-- name    : ColomboGeneralK2.Odd.integral_labelled_eq_ordered_volterra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:18:34.561314+00:00
-- url     : https://prove2.me/theorems/178d1b6d-6317-557f-920f-8e913f9d2f39
-- title:
--   Odd: integral labelled eq ordered volterra
-- statement:
--   The full labelled integral equals the ordered double-chamber integral
--   after the two independent antisymmetrizations.  No factorial occurs.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L824-L860
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L824-L860

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.integral_labelled_eq_ordered_volterra {m : Nat} (q : Nat)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real) :
    (∫ z : (Fin m → Real) × (Fin m → Real),
        labelledVolterraDet q x s u z.1 z.2
        ∂((tupleVolume m).prod (tupleVolume m))) =
      ∫ z in orderedChamber m ×ˢ orderedChamber m,
        volterraIntegrand q x s u z
        ∂((tupleVolume m).prod (tupleVolume m)) := by sorry
