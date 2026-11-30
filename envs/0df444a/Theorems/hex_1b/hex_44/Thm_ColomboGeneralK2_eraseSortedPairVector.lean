-- Prove2me | Theorems.hex_1b.hex_44.Thm_ColomboGeneralK2_eraseSortedPairVector
-- name    : ColomboGeneralK2.eraseSortedPairVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:44.963641+00:00
-- url     : https://prove2.me/theorems/1b44f729-596c-556c-bcb1-5c975d9ae703
-- title:
--   Colombo General K2: erase Sorted Pair Vector
-- statement:
--   The Colombo General K2 construction uses the erase Sorted Pair Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L109-L126
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/GeneralADMS.lean#L109-L126

import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
set_option autoImplicit true
open ColomboGeneralK2

theorem ColomboGeneralK2.eraseSortedPairVector {I : Type*} [LinearOrder I] {n : Nat} (S : Finset I)
    (hs : S.card = n + 1) (h : Fin (n + 1)) :
    let v := sortedPairVectorOfCard S hs
    erasePairVector v h =
      sortedPairVectorOfCard (S.erase (v.get h)) (by
        rw [Finset.card_erase_of_mem]
        · omega
        · exact sortedPairVectorOfCard_get_mem S hs h) := by sorry
