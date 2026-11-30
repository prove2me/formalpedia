-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanTN.seamSolidWindow_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:22.756156+00:00
-- url     : https://prove2.me/submissions/61046e2b-ba5d-435d-8cca-d8ca43007ed3

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
import Theorems.hex_72.hex_36.Thm_ColomboGeneralK2_Odd_TwoFanTN_seamSolidWindow_rows_comp
import Theorems.hex_00.hex_79.Thm_ColomboGeneralK2_Odd_TwoFanTN_seamSolidWindow_cols_comp

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)
namespace ColomboGeneralK2.Odd.TwoFanTN
theorem _root_.solution (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart < m)
    (hcross : m < colStart + k) (hcol : colStart + k ≤ 2 * m)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol)) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (seamSolidWindow D k rowStart colStart hrow hleft hcross hcol).fanRows
      (seamSolidWindow D k rowStart colStart hrow hleft hcross hcol).fanCols := by
  rw [seamSolidWindow_rows_comp, seamSolidWindow_cols_comp]
  exact hsupp.comp
    (seamSolidOrderIso D k rowStart colStart hrow hleft hcross hcol).toOrderEmbedding
end ColomboGeneralK2.Odd.TwoFanTN
