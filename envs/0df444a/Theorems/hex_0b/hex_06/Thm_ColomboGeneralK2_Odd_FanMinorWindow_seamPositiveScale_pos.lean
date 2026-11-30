-- Prove2me | Theorems.hex_0b.hex_06.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamPositiveScale_pos
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.seamPositiveScale_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:50.357527+00:00
-- url     : https://prove2.me/theorems/0b06aff3-f168-46ae-b9b8-f064ea17ac56
-- title:
--   Fan Minor Window: seam Positive Scale pos
-- statement:
--   The Fan Minor Window construction uses the seam Positive Scale pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L699-L728
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L699-L728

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.seamPositiveScale_pos (W : FanMinorWindow D)
    (hq0 : 0 < W.q)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) (t : Fin W.q) :
    0 < W.seamPositiveScale hq0 t := by sorry
