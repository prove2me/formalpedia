-- Prove2me | solution 1 for ColomboGeneralK2.Odd.twoFan_criticalSplit_isTotallyNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:59.205431+00:00
-- url     : https://prove2.me/submissions/76d8c1f2-03cd-4cc9-a799-74ed50e8f7cf

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
import Theorems.hex_7b.hex_3a.Thm_ColomboGeneralK2_Odd_twoFanCoefficientMatrix_tn
import Theorems.hex_a9.hex_18.Thm_ColomboGeneralK2_Odd_criticalSplit_isTotallyNonnegative_rectangular


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m)
    (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (B : Matrix (Fin (2 * m)) (Fin (3 * m - 1)) ℝ)
    (hfactor : H = B * twoFanCoefficientMatrix D)
    (hB : IsTotallyNonnegative B) :
    IsTotallyNonnegative H :=
  criticalSplit_isTotallyNonnegative_rectangular H B (twoFanCoefficientMatrix D)
    hfactor hB (twoFanCoefficientMatrix_tn D)
end ColomboGeneralK2.Odd
