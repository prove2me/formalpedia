-- Prove2me | Theorems.hex_0a.hex_64.Thm_ColomboGeneralK2_Odd_TwoFanData_beta_last
-- name    : ColomboGeneralK2.Odd.TwoFanData.beta_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:05.292158+00:00
-- url     : https://prove2.me/theorems/0a64a0ba-789c-4050-9c88-d53e7502ec72
-- title:
--   Two Fan Data: beta last
-- statement:
--   The last right merge rank is the last merged position.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanData.lean#L336-L379
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanData.lean#L336-L379

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.TwoFanData.beta_last {m : Nat} (D : TwoFanData m) :
    D.beta ⟨m - 1, by have hm := D.hm; omega⟩ =
      ⟨2 * m - 1, by have hm := D.hm; omega⟩ := by sorry
