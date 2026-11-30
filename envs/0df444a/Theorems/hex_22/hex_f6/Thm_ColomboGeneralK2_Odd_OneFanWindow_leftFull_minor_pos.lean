-- Prove2me | Theorems.hex_22.hex_f6.Thm_ColomboGeneralK2_Odd_OneFanWindow_leftFull_minor_pos
-- name    : ColomboGeneralK2.Odd.OneFanWindow.leftFull_minor_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:54:09.596134+00:00
-- url     : https://prove2.me/theorems/22f6201a-a18f-5f6f-9599-1cf05e9598d9
-- title:
--   One Fan Window: left Full minor pos
-- statement:
--   The supported full left one-fan minor is positive.  This is the missing
--   order-`m` endpoint of the sliding-root argument: expansion in the first
--   column leaves the already-small full cofactor window.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L284-L364
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L284-L364

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.leftFull_minor_pos (D : TwoFanData m) :
    0 < (leftFullWindow D).minor := by sorry
