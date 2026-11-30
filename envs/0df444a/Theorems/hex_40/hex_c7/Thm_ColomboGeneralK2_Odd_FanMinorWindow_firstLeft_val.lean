-- Prove2me | Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:41:04.368667+00:00
-- url     : https://prove2.me/theorems/40c70b3d-791f-4106-8283-1940a1a8d3b2
-- title:
--   Fan Minor Window: first Left val
-- statement:
--   The Fan Minor Window construction uses the first Left val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L228-L229
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L228-L229

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val (W : FanMinorWindow D) (hell : 0 < W.ell) :
    (W.firstLeft hell : Nat) = m - W.ell := by sorry

attribute [defeq] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
