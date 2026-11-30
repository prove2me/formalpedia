-- Prove2me | Theorems.hex_29.hex_22.Thm_ColomboGeneralK2_localPf_map
-- name    : ColomboGeneralK2.localPf_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:19:16.216137+00:00
-- url     : https://prove2.me/theorems/2922d312-d37a-4b1d-b3b3-a439e957e719
-- title:
--   Colombo General K2: local Pf map
-- statement:
--   The sufficient-fuel wrapper inherits simultaneous reindexing.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/PfAgreement.lean#L84-L88
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/PfAgreement.lean#L84-L88

import Definitions.hex_09.hex_57.Def_ColomboGeneralK2_GeneralADMS
import Mathlib.Data.List.FinRange
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
set_option autoImplicit true
open ColomboGeneralK2
variable {R I J : Type*} [CommRing R]

theorem ColomboGeneralK2.localPf_map (A : I → I → R) (f : J → I) (js : List J) :
    localPf A (js.map f) =
      localPf (fun i j ↦ A (f i) (f j)) js := by sorry
