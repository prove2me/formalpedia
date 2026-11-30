-- Prove2me | Theorems.hex_43.hex_bc.Thm_ColomboGeneralK2_Odd_smallJLast_gap_cols_eq
-- name    : ColomboGeneralK2.Odd.smallJLast_gap_cols_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:54.212134+00:00
-- url     : https://prove2.me/theorems/43bc4d7b-7c52-4432-a5f5-7c10b49fd0ee
-- title:
--   Odd: small JLast gap cols eq
-- statement:
--   The Odd construction uses the small JLast gap cols eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L549-L559
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L549-L559

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.smallJLast_gap_cols_eq {c n : Nat}
    (cols : Fin (n + 2) ↪o Fin c) (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat)) :
    (OddPlucker.smallJLastEmb (gapSlot i)).comp
        (insertGapOrderEmb cols i hgap) =
      (Fin.succOrderEmb (n + 1)).comp cols := by sorry
