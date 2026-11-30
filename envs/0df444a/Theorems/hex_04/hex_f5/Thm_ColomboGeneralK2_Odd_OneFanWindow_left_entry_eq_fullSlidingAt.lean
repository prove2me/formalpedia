-- Prove2me | Theorems.hex_04.hex_f5.Thm_ColomboGeneralK2_Odd_OneFanWindow_left_entry_eq_fullSlidingAt
-- name    : ColomboGeneralK2.Odd.OneFanWindow.left_entry_eq_fullSlidingAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:15.960157+00:00
-- url     : https://prove2.me/theorems/04f56538-a412-47e7-bf08-e81dacbeb2c1
-- title:
--   One Fan Window: left entry eq full Sliding At
-- statement:
--   In a small supported left-only window, the support mask agrees with the
--   full sliding evaluation at every selected point.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L295-L332
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L295-L332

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

theorem ColomboGeneralK2.Odd.OneFanWindow.left_entry_eq_fullSlidingAt (W : OneFanWindow D)
    (hside : W.side = .left) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) (v p : Fin W.q) :
    twoFanCoefficientMatrix D (W.rows v) (W.cols p) =
      fullSlidingAt D (W.rows v) (W.leftPoints p) := by sorry
