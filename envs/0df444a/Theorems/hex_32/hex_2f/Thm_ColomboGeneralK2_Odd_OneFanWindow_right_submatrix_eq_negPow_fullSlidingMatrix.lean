-- Prove2me | Theorems.hex_32.hex_2f.Thm_ColomboGeneralK2_Odd_OneFanWindow_right_submatrix_eq_negPow_fullSlidingMatrix
-- name    : ColomboGeneralK2.Odd.OneFanWindow.right_submatrix_eq_negPow_fullSlidingMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:17.365263+00:00
-- url     : https://prove2.me/theorems/322f6317-3786-531a-a378-2ce051781d97
-- title:
--   One Fan Window: right submatrix eq neg Pow full Sliding Matrix
-- statement:
--   The whole selected right block is the full sliding-evaluation matrix up
--   to the fixed factor-reversal sign in every entry.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L405-L413
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L405-L413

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

theorem ColomboGeneralK2.Odd.OneFanWindow.right_submatrix_eq_negPow_fullSlidingMatrix (W : OneFanWindow D)
    (hside : W.side = .right) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) :
    (twoFanCoefficientMatrix D).submatrix W.rows W.cols =
      Matrix.of (fun v p ↦
        (-1 : ℝ) ^ (m - 2) * fullSlidingAt D (W.rows v) (W.rightPoints p)) := by sorry
