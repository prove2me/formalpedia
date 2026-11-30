-- Prove2me | Theorems.hex_27.hex_79.Thm_ColomboGeneralK2_Odd_TwoFanTN_matrixMinor_comp_orderIso
-- name    : ColomboGeneralK2.Odd.TwoFanTN.matrixMinor_comp_orderIso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:09.474362+00:00
-- url     : https://prove2.me/theorems/2779b327-d519-45f1-8e8b-c467e906b8b0
-- title:
--   Two Fan TN: matrix Minor comp order Iso
-- statement:
--   The Two Fan TN construction uses the matrix Minor comp order Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L151-L162
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L151-L162

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanTN.matrixMinor_comp_orderIso
    {r c a b : Nat} (A : Matrix (Fin r) (Fin c) ℝ)
    (rows : Fin b ↪o Fin r) (cols : Fin b ↪o Fin c)
    (e : Fin a ≃o Fin b) :
    matrixMinor A (e.toOrderEmbedding.comp rows) (e.toOrderEmbedding.comp cols) =
      matrixMinor A rows cols := by sorry
