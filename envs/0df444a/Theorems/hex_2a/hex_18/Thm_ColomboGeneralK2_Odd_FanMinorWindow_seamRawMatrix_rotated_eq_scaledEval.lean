-- Prove2me | Theorems.hex_2a.hex_18.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamRawMatrix_rotated_eq_scaledEval
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamRawMatrix_rotated_eq_scaledEval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:43.878722+00:00
-- url     : https://prove2.me/theorems/2a18a10b-8ef4-5d3f-a07f-4bab626135bb
-- title:
--   Fan Minor Window: seam Raw Matrix rotated eq scaled Eval
-- statement:
--   After block rotation, every raw column is its common scalar times the
--   corresponding arbitrary-order sliding-root evaluation column.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L736-L777
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L736-L777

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamRawMatrix_rotated_eq_scaledEval (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    W.seamRawMatrix.submatrix id W.seamBlockRotate =
      Matrix.of (fun v t ↦ W.seamColumnScale (by unfold q; omega) t *
        OddSlidingRootBasis.evalMatrix W.q W.seamA W.seamB W.seamPoints v t) := by sorry
