-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:17:14.328135+00:00
-- url     : https://prove2.me/submissions/8189e0d7-94ee-4aa2-af72-c2f0df5f4fa6

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot

set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) (i : Fin k)
    (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat))
    (j : Fin (k + 1)) :
    insertGapOrderEmb e i hgap ((gapSlot i).succAbove j) = e j := by
  simp [insertGapOrderEmb, insertGapFun]
end ColomboGeneralK2.Odd
