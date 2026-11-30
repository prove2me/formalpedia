-- Prove2me | Theorems.hex_48.hex_3b.Thm_ColomboGeneralK2_Odd_TwoFanData_alpha_le_beta_pred_add_one
-- name    : ColomboGeneralK2.Odd.TwoFanData.alpha_le_beta_pred_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:48:04.398634+00:00
-- url     : https://prove2.me/theorems/483bfb45-e5bf-52d6-9444-b4fe94c1fc12
-- title:
--   Two Fan Data: alpha le beta pred add one
-- statement:
--   In a labelled Dyck merge, every noninitial left event occurs no later
--   than one rank after the preceding right event.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWidthOne.lean#L18-L75
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanWidthOne.lean#L18-L75

import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_42.hex_88.Def_ColomboGeneralK2_OddTwoFanWidthOne
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.TwoFanData.alpha_le_beta_pred_add_one {m : Nat} (D : TwoFanData m)
    (a : Nat) (ha : 0 < a) (ham : a < m) :
    (D.alpha ⟨a, ham⟩ : Nat) ≤
      (D.beta ⟨a - 1, by omega⟩ : Nat) + 1 := by sorry
