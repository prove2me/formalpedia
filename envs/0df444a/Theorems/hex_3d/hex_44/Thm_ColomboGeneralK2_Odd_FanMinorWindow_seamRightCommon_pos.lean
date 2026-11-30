-- Prove2me | Theorems.hex_3d.hex_44.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamRightCommon_pos
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamRightCommon_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:37.660282+00:00
-- url     : https://prove2.me/theorems/3d445a88-c18e-5a31-978d-e7274d1d2ed1
-- title:
--   Fan Minor Window: seam Right Common pos
-- statement:
--   On a selected right point, the reversed common factors are positive.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L612-L645
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L612-L645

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamRightCommon_pos (W : FanMinorWindow D) (hq0 : 0 < W.q)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) (t : Fin W.b) :
    0 < W.seamRightCommon hq0
      (D.u ⟨W.c + (t : Nat), by
        have := W.cb_le
        have := t.isLt
        omega⟩) := by sorry
