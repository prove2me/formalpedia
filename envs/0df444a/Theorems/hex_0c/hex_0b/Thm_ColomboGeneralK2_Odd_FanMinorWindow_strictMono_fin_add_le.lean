-- Prove2me | Theorems.hex_0c.hex_0b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_strictMono_fin_add_le
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.strictMono_fin_add_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:42:05.873273+00:00
-- url     : https://prove2.me/theorems/0c0b8938-fd2b-4194-bf0d-cdb46be2a309
-- title:
--   Fan Minor Window: strict Mono fin add le
-- statement:
--   A strictly increasing finite-ordinal map gains at least one ambient
--   rank for each increase of its source index.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L138-L157
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWindows.lean#L138-L157

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.strictMono_fin_add_le {n p : Nat} (f : Fin n → Fin p)
    (hf : StrictMono f) (i : Fin n) (d : Nat) (h : (i : Nat) + d < n) :
    (f i : Nat) + d ≤ (f ⟨(i : Nat) + d, h⟩ : Nat) := by sorry
