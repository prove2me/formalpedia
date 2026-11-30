-- Prove2me | Theorems.hex_35.hex_88.Thm_ColomboGeneralK2_Odd_OneFanWindow_fullSlidingAt_eq_zero_of_mergeRank_in_slide
-- name    : ColomboGeneralK2.Odd.OneFanWindow.fullSlidingAt_eq_zero_of_mergeRank_in_slide
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:45:39.878711+00:00
-- url     : https://prove2.me/theorems/35885cdf-1285-5546-a8bd-f9deb953bab7
-- title:
--   One Fan Window: full Sliding At eq zero of merge Rank in slide
-- statement:
--   If a merged knot lies in a degree-`m-2` sliding interval, its evaluation
--   of the corresponding full sliding product is zero.  This is the basic
--   mask-to-root bridge used below.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L273-L291
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L273-L291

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

theorem ColomboGeneralK2.Odd.OneFanWindow.fullSlidingAt_eq_zero_of_mergeRank_in_slide
    (D : TwoFanData m) (i : Fin (3 * m - 1)) (r : Fin (2 * m))
    (hbefore : (r : Nat) < (i : Nat))
    (hafter : (i : Nat) ≤ m - 2 + (r : Nat)) :
    fullSlidingAt D i (D.z r) = 0 := by sorry
