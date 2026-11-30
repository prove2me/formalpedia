-- Prove2me | Theorems.hex_0d.hex_34.Thm_ColomboGeneralK2_Odd_splitDet_volterra
-- name    : ColomboGeneralK2.Odd.splitDet_volterra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:44:42.746137+00:00
-- url     : https://prove2.me/theorems/0d34aa5c-ffda-4076-a7e3-ef335f02c748
-- title:
--   Odd: split Det volterra
-- statement:
--   Paper-indexed exact Volterra recurrence for every `p≥1`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L885-L895
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L885-L895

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

theorem ColomboGeneralK2.Odd.splitDet_volterra {m p : Nat} (hp : 1 ≤ p)
    (x : Fin (2 * m) → Real) (s u : Fin m → Real) :
    splitDet p x s u =
      (p : Real) ^ (2 * m) *
        ∫ z in orderedChamber m ×ˢ orderedChamber m,
          volterraIntegrand (p - 1) x s u z
          ∂((tupleVolume m).prod (tupleVolume m)) := by sorry
