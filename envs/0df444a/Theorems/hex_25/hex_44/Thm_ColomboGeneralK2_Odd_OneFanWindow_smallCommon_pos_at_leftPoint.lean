-- Prove2me | Theorems.hex_25.hex_44.Thm_ColomboGeneralK2_Odd_OneFanWindow_smallCommon_pos_at_leftPoint
-- name    : ColomboGeneralK2.Odd.OneFanWindow.smallCommon_pos_at_leftPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:36.928199+00:00
-- url     : https://prove2.me/theorems/2544eae9-1174-4fa5-a057-515fc7aa58f4
-- title:
--   One Fan Window: small Common pos at left Point
-- statement:
--   Every common factor is positive at every selected left sample point of a
--   supported small window.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L615-L644
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L615-L644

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

theorem ColomboGeneralK2.Odd.OneFanWindow.smallCommon_pos_at_leftPoint (W : OneFanWindow D)
    (hside : W.side = .left) (_hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) (p : Fin W.q) : 0 < W.smallCommon (W.leftPoints p) := by sorry
