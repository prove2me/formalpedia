-- Prove2me | Theorems.hex_24.hex_c0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_beta
-- name    : ColomboGeneralK2.Odd.TwoFanData.openKnot_beta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:43:02.17737+00:00
-- url     : https://prove2.me/theorems/24c07e29-14fd-5a4b-881e-384ee9dfe872
-- title:
--   Two Fan Data: open Knot beta
-- statement:
--   A right sample knot is the open knot at its merge rank.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L89-L91
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L89-L91

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanData.openKnot_beta (j : Fin m) :
    D.openKnot (D.mergeOpenIndex (D.beta j)) = D.u j := by sorry
