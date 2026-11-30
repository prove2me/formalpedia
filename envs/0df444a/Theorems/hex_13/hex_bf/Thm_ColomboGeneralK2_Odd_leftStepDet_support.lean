-- Prove2me | Theorems.hex_13.hex_bf.Thm_ColomboGeneralK2_Odd_leftStepDet_support
-- name    : ColomboGeneralK2.Odd.leftStepDet_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:18.70629+00:00
-- url     : https://prove2.me/theorems/13bff35c-90a8-568e-8a92-234da60b168f
-- title:
--   Odd: left Step Det support
-- statement:
--   Nonzero left step determinant support forces the coordinatewise left
--   inequalities `a_i<s_i`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L303-L308
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddVolterra.lean#L303-L308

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

theorem ColomboGeneralK2.Odd.leftStepDet_support {m : Nat} {a s : Fin m → Real}
    (ha : StrictMono a) (hs : StrictMono s) (hdet : leftStepDet a s ≠ 0) :
    ∀ i, a i < s i := by sorry
