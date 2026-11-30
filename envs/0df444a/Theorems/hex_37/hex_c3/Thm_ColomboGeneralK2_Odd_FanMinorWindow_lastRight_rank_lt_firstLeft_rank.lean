-- Prove2me | Theorems.hex_37.hex_c3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_rank_lt_firstLeft_rank
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.lastRight_rank_lt_firstLeft_rank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:52:14.539631+00:00
-- url     : https://prove2.me/theorems/37c39ad6-b4e0-5820-ae1c-0dca93ba13cd
-- title:
--   Fan Minor Window: last Right rank lt first Left rank
-- statement:
--   On the nonempty small seam the final selected right knot precedes the
--   first selected left knot in the merged order.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L443-L455
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L443-L455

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

theorem ColomboGeneralK2.Odd.FanMinorWindow.lastRight_rank_lt_firstLeft_rank (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    (D.beta (W.lastRight hb) : Nat) < (D.alpha (W.firstLeft hell) : Nat) := by sorry
