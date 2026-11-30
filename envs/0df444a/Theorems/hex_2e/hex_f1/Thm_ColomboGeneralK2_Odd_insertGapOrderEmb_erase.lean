-- Prove2me | Theorems.hex_2e.hex_f1.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_erase
-- name    : ColomboGeneralK2.Odd.insertGapOrderEmb_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:39:08.657517+00:00
-- url     : https://prove2.me/theorems/2ef1495e-fd08-5c8f-a09c-2c9e0c63d5f5
-- title:
--   Odd: insert Gap Order Emb erase
-- statement:
--   Erasing the inserted slot recovers the original increasing selection.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L264-L270
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircaseSupport.lean#L264-L270

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.insertGapOrderEmb_erase {k n : Nat} (e : Fin (k + 1) ↪o Fin n)
    (i : Fin k) (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat)) :
    (gapSlot i).succAboveOrderEmb.comp (insertGapOrderEmb e i hgap) = e := by sorry
