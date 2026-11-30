-- Prove2me | Theorems.hex_42.hex_d8.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanCols_left_val
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.fanCols_left_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:52.914176+00:00
-- url     : https://prove2.me/theorems/42d8cfde-093e-4cda-84b2-ba863ae2bf0f
-- title:
--   Fan Minor Window: fan Cols left val
-- statement:
--   Value formula on the left part of the selected columns.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L97-L101
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L97-L101

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.fanCols_left_val (W : FanMinorWindow D) (t : Fin W.ell) :
    ((W.fanCols (Fin.castAdd W.b t) : Fin (2 * m)) : Nat) =
      m - W.ell + (t : Nat) := by sorry
