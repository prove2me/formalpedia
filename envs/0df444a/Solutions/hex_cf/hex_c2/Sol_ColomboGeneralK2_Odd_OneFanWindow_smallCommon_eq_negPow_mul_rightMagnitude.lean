-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.smallCommon_eq_negPow_mul_rightMagnitude
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:26.801064+00:00
-- url     : https://prove2.me/submissions/5f286ca9-b45a-4a60-a3c1-9c42d7dc34c7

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
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D)
    (_hq : W.q ≤ m - 1) (y : ℝ) :
    W.smallCommon y = (-1 : ℝ) ^ (m - 1 - W.q) *
      W.smallCommonRightMagnitude y := by
  rw [smallCommon, smallCommonRightMagnitude]
  have hcard : (Ico W.q (m - 1)).card = m - 1 - W.q := Nat.card_Ico _ _
  simp_rw [show ∀ n : Nat, y - W.rootAt n = -(W.rootAt n - y) by intro n; ring]
  rw [Finset.prod_neg, hcard]
end ColomboGeneralK2.Odd.OneFanWindow
