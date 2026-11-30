-- Prove2me | Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
-- name    : ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:41:24.806778+00:00
-- url     : https://prove2.me/theorems/26e03591-8d43-4271-870c-3395e26d5120
-- title:
--   Two Fan Data: open Knot merge Open Index
-- statement:
--   The central block of the open vector is literally the merged knot list.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L34-L45
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L34-L45

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex (q : Fin (2 * m)) :
    D.openKnot (D.mergeOpenIndex q) = D.z q := by sorry
