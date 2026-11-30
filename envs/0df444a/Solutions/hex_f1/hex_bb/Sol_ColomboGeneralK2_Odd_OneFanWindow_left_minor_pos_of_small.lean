-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.left_minor_pos_of_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:34:55.398607+00:00
-- url     : https://prove2.me/submissions/523d2722-a909-462e-a0a4-894ea32cd118

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_7d.hex_71.Thm_ColomboGeneralK2_Odd_OneFanWindow_leftPoints_strictMono
import Theorems.hex_07.hex_ee.Thm_ColomboGeneralK2_Odd_OneFanWindow_left_submatrix_eq_fullSlidingMatrix
import Theorems.hex_07.hex_fa.Thm_ColomboGeneralK2_Odd_OneFanWindow_smallA_lt_smallB
import Theorems.hex_25.hex_44.Thm_ColomboGeneralK2_Odd_OneFanWindow_smallCommon_pos_at_leftPoint
import Theorems.hex_8a.hex_bf.Thm_ColomboGeneralK2_Odd_OneFanWindow_fullSlidingMatrix_eq_smallCommon_mul_evalMatrix_left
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
    (hside : W.side = .left) (_hqpos : 0 < W.q) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) : 0 < W.minor := by
  unfold minor matrixMinor
  rw [W.left_submatrix_eq_fullSlidingMatrix hside hq hsupp,
    W.fullSlidingMatrix_eq_smallCommon_mul_evalMatrix_left hq,
    Matrix.det_mul_row]
  apply mul_pos
  · apply Finset.prod_pos
    intro p hp
    exact W.smallCommon_pos_at_leftPoint hside hq hsupp p
  · apply OddSlidingRootBasis.det_evalMatrix_pos
    · intro i j hij hj
      exact W.smallA_lt_smallB hq i j hij hj
    · exact W.leftPoints_strictMono
end ColomboGeneralK2.Odd.OneFanWindow
