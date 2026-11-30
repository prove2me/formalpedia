-- Prove2me | Theorems.hex_00.hex_79.Thm_ColomboGeneralK2_Odd_TwoFanTN_seamSolidWindow_cols_comp
-- name    : ColomboGeneralK2.Odd.TwoFanTN.seamSolidWindow_cols_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:12.363138+00:00
-- url     : https://prove2.me/theorems/00791228-4e44-471d-9c4b-eeb1ca975418
-- title:
--   Two Fan TN: seam Solid Window cols comp
-- statement:
--   The Two Fan TN construction uses the seam Solid Window cols comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L122-L149
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L122-L149

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanTN.seamSolidWindow_cols_comp (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart < m)
    (hcross : m < colStart + k) (hcol : colStart + k ≤ 2 * m) :
    (seamSolidWindow D k rowStart colStart hrow hleft hcross hcol).fanCols =
      (seamSolidOrderIso D k rowStart colStart hrow hleft hcross hcol).toOrderEmbedding.comp
        (intervalOrderEmb colStart hcol) := by sorry
