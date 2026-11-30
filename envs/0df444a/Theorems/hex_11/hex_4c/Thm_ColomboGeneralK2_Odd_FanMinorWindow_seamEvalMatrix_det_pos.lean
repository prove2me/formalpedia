-- Prove2me | Theorems.hex_11.hex_4c.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamEvalMatrix_det_pos
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamEvalMatrix_det_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:24.043324+00:00
-- url     : https://prove2.me/theorems/114cdb50-ab4d-5ffe-a3a0-bb923b0707ec
-- title:
--   Fan Minor Window: seam Eval Matrix det pos
-- statement:
--   The genuine order-`q` sliding-root evaluation determinant at the
--   right-first seam points is strictly positive.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L558-L564
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L558-L564

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamEvalMatrix_det_pos (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    0 < (OddSlidingRootBasis.evalMatrix W.q W.seamA W.seamB W.seamPoints).det := by sorry
