-- Prove2me | Theorems.hex_17.hex_c8.Thm_ColomboGeneralK2_Odd_OneFanWindow_right_entry_eq_negPow_fullSlidingAt
-- name    : ColomboGeneralK2.Odd.OneFanWindow.right_entry_eq_negPow_fullSlidingAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:09.836333+00:00
-- url     : https://prove2.me/theorems/17c802ee-9d3f-5c24-834b-ec9853e67eea
-- title:
--   One Fan Window: right entry eq neg Pow full Sliding At
-- statement:
--   In a small supported right-only window, the support mask agrees with the
--   full sliding evaluation, with the fixed factor-reversal sign.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L350-L389
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L350-L389

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.right_entry_eq_negPow_fullSlidingAt (W : OneFanWindow D)
    (hside : W.side = .right) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) (v p : Fin W.q) :
    twoFanCoefficientMatrix D (W.rows v) (W.cols p) =
      (-1 : ℝ) ^ (m - 2) * fullSlidingAt D (W.rows v) (W.rightPoints p) := by sorry
