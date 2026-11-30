-- Prove2me | Theorems.hex_40.hex_41.Thm_ColomboGeneralK2_Odd_TwoFanData_s_lt_u
-- name    : ColomboGeneralK2.Odd.TwoFanData.s_lt_u
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:29:02.111582+00:00
-- url     : https://prove2.me/theorems/4041cee5-aa28-5204-b25c-9d0e5f6bde8d
-- title:
--   Two Fan Data: s lt u
-- statement:
--   The labelled pair order gives the strict point order `s_j < u_j`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L94-L95
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L94-L95

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanData.s_lt_u (j : Fin m) : D.s j < D.u j := by sorry
