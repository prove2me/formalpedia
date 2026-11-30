-- Prove2me | Theorems.hex_07.hex_ee.Thm_ColomboGeneralK2_Odd_OneFanWindow_left_submatrix_eq_fullSlidingMatrix
-- name    : ColomboGeneralK2.Odd.OneFanWindow.left_submatrix_eq_fullSlidingMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:15.661389+00:00
-- url     : https://prove2.me/theorems/07eee6f5-08b8-5d9f-83e7-a5d65faab707
-- title:
--   One Fan Window: left submatrix eq full Sliding Matrix
-- statement:
--   The whole selected left block is the full sliding-evaluation matrix in
--   the small range.  In particular this equality contains no assumed sign or
--   determinant formula.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L394-L401
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L394-L401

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

theorem ColomboGeneralK2.Odd.OneFanWindow.left_submatrix_eq_fullSlidingMatrix (W : OneFanWindow D)
    (hside : W.side = .left) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) :
    (twoFanCoefficientMatrix D).submatrix W.rows W.cols =
      Matrix.of (fun v p ↦ fullSlidingAt D (W.rows v) (W.leftPoints p)) := by sorry
