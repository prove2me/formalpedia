-- Prove2me | Theorems.hex_0b.hex_c6.Thm_ColomboGeneralK2_Odd_TwoFanTN_rightSolidWindow_diagonalSupported
-- name    : ColomboGeneralK2.Odd.TwoFanTN.rightSolidWindow_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:54:35.14629+00:00
-- url     : https://prove2.me/theorems/0bc6330f-047c-5c02-a2c2-62a6d2b96a65
-- title:
--   Two Fan TN: right Solid Window diagonal Supported
-- statement:
--   The Two Fan TN construction uses the right Solid Window diagonal Supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L175-L184
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanTN.lean#L175-L184

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanTN.rightSolidWindow_diagonalSupported (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hright : m ≤ colStart)
    (hcol : colStart + k ≤ 2 * m)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol)) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (rightSolidWindow D k rowStart colStart hrow hright hcol).rows
      (rightSolidWindow D k rowStart colStart hrow hright hcol).cols := by sorry
