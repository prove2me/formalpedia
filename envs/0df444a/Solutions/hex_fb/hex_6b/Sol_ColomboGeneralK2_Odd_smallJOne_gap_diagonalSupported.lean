-- Prove2me | solution 1 for ColomboGeneralK2.Odd.smallJOne_gap_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:51.299874+00:00
-- url     : https://prove2.me/submissions/f9f3f56f-2efa-4b2a-ac65-616351dd88a9

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_a8.hex_f0.Thm_ColomboGeneralK2_Odd_smallJOne_gap_cols_eq

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat)) :
    DiagonalSupported S ((OddPlucker.topEmb n).comp rows)
      ((OddPlucker.smallJOneEmb (gapSlot i) (by
        change (i : Nat) + 1 < n + 2
        omega)).comp (insertGapOrderEmb cols i hgap)) := by
  rw [smallJOne_gap_cols_eq cols i hgap]
  exact hsupp.comp (OddPlucker.topEmb n)
end ColomboGeneralK2.Odd
