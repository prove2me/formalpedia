-- Prove2me | Theorems.hex_47.hex_0a.Thm_ColomboGeneralK2_Odd_common_gap_diagonalSupported
-- name    : ColomboGeneralK2.Odd.common_gap_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:49:10.315133+00:00
-- url     : https://prove2.me/theorems/470a1858-4c68-53ff-8e9d-10be8307120f
-- title:
--   Odd: common gap diagonal Supported
-- statement:
--   The Odd construction uses the common gap diagonal Supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L625-L636
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L625-L636

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.common_gap_diagonalSupported
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat)) :
    DiagonalSupported S ((OddPlucker.middleEmb n).comp rows)
      ((OddPlucker.commonColEmb (gapSlot i)).comp
        (insertGapOrderEmb cols i hgap)) := by sorry
