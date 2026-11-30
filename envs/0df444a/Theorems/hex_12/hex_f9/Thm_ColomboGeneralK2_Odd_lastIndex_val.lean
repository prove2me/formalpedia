-- Prove2me | Theorems.hex_12.hex_f9.Thm_ColomboGeneralK2_Odd_lastIndex_val
-- name    : ColomboGeneralK2.Odd.lastIndex_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:32:15.25608+00:00
-- url     : https://prove2.me/theorems/12f9b7bc-72fc-5775-a9c2-a6ecf80614aa
-- title:
--   Odd: last Index val
-- statement:
--   The Odd construction uses the last Index val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L65-L66
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCentralSimplex.lean#L65-L66

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Mathlib.MeasureTheory.Measure.OpenPos
import Definitions.hex_93.hex_3f.Def_ColomboGeneralK2_OddCentralSimplex
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
noncomputable section

theorem ColomboGeneralK2.Odd.lastIndex_val {m : Nat} (hm : 0 < m) :
    (lastIndex hm : Nat) = m - 1 := by sorry

attribute [defeq] ColomboGeneralK2.Odd.lastIndex_val
