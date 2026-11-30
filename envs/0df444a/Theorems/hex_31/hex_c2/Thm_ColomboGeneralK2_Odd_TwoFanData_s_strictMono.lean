-- Prove2me | Theorems.hex_31.hex_c2.Thm_ColomboGeneralK2_Odd_TwoFanData_s_strictMono
-- name    : ColomboGeneralK2.Odd.TwoFanData.s_strictMono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:13.507498+00:00
-- url     : https://prove2.me/theorems/31c2fc12-282e-5e54-8ef5-f99e70ec7696
-- title:
--   Two Fan Data: s strict Mono
-- statement:
--   The labelled left knots are strictly increasing.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanData.lean#L123-L126
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanData.lean#L123-L126

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.TwoFanData.s_strictMono {m : Nat} (D : TwoFanData m) :
    StrictMono D.s := by sorry
