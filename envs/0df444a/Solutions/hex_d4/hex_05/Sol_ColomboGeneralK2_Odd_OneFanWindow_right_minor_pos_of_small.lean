-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.right_minor_pos_of_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:20.911263+00:00
-- url     : https://prove2.me/submissions/dd1d96ff-ea05-46a0-87c2-2d0c40b97558

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_aa.hex_ec.Thm_ColomboGeneralK2_Odd_OneFanWindow_rightPoints_strictMono
import Theorems.hex_07.hex_fa.Thm_ColomboGeneralK2_Odd_OneFanWindow_smallA_lt_smallB
import Theorems.hex_81.hex_1b.Thm_ColomboGeneralK2_Odd_OneFanWindow_smallCommonRightMagnitude_pos_at_rightPoint
import Theorems.hex_6c.hex_a4.Thm_ColomboGeneralK2_Odd_OneFanWindow_rightScale_prod_eq_rightMagnitude_prod
import Theorems.hex_b2.hex_20.Thm_ColomboGeneralK2_Odd_OneFanWindow_right_submatrix_eq_rightScale_mul_evalMatrix
import Theorems.hex_72.hex_8d.Thm_ColomboGeneralK2_OddSlidingRootBasis_det_evalMatrix_pos


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D)
    (hside : W.side = .right) (hqpos : 0 < W.q) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) : 0 < W.minor := by
  unfold minor matrixMinor
  rw [W.right_submatrix_eq_rightScale_mul_evalMatrix hside hq hsupp,
    Matrix.det_mul_row, W.rightScale_prod_eq_rightMagnitude_prod hqpos hq]
  apply mul_pos
  · apply Finset.prod_pos
    intro p hp
    exact W.smallCommonRightMagnitude_pos_at_rightPoint hside hq hsupp p
  · apply OddSlidingRootBasis.det_evalMatrix_pos
    · intro i j hij hj
      exact W.smallA_lt_smallB hq i j hij hj
    · exact W.rightPoints_strictMono
end ColomboGeneralK2.Odd.OneFanWindow
