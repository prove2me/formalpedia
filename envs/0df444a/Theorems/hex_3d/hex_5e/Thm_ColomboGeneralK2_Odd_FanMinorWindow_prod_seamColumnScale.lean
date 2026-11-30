-- Prove2me | Theorems.hex_3d.hex_5e.Thm_ColomboGeneralK2_Odd_FanMinorWindow_prod_seamColumnScale
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.prod_seamColumnScale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:50.333144+00:00
-- url     : https://prove2.me/theorems/3d5eec1a-310c-59e0-8e2a-eea5e8d2ae04
-- title:
--   Fan Minor Window: prod seam Column Scale
-- statement:
--   Product of the rotated column scalars, with the `b(q-1)` right-column
--   sign recorded explicitly.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L788-L808
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L788-L808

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.prod_seamColumnScale (W : FanMinorWindow D)
    (hq0 : 0 < W.q) (hq : W.q ≤ m - 1) :
    (∏ t : Fin W.q, W.seamColumnScale hq0 t) =
      (-1 : ℝ) ^ (W.b * (W.q - 1)) *
        ∏ t : Fin W.q, W.seamPositiveScale hq0 t := by sorry
