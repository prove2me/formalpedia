-- Prove2me | Theorems.hex_2f.hex_47.Thm_ColomboGeneralK2_Odd_splitMatrix_self
-- name    : ColomboGeneralK2.Odd.splitMatrix_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:27:02.40916+00:00
-- url     : https://prove2.me/theorems/2f470137-2af9-4981-a171-e6e1432a28aa
-- title:
--   Odd: split Matrix self
-- statement:
--   The Odd construction uses the split Matrix self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMVP1Signatures.lean#L39-L42
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMVP1Signatures.lean#L39-L42

import Definitions.hex_9b.hex_c9.Def_ColomboGeneralK2_OddDeBruijnAnalyticTargets
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.Odd.splitMatrix_self {m : Nat} (r : Nat) (x : Fin (2 * m) → Real)
    (t : Fin m → Real) :
    splitMatrix r x t t = groupedSplitMatrix r x t := by sorry

attribute [defeq] ColomboGeneralK2.Odd.splitMatrix_self
