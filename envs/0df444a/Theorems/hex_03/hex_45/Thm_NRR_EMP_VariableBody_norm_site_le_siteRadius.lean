-- Prove2me | Theorems.hex_03.hex_45.Thm_NRR_EMP_VariableBody_norm_site_le_siteRadius
-- name    : NRR.EMP.VariableBody.norm_site_le_siteRadius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:48:31.576211+00:00
-- url     : https://prove2.me/theorems/0345ccce-2e27-428d-a1bb-d33d15868219
-- title:
--   Variable Body: norm site le site Radius
-- statement:
--   The Variable Body construction uses the norm site le site Radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L102-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L102-L105

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
set_option autoImplicit true
open NRR NRR.Geometry
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}

theorem NRR.EMP.VariableBody.norm_site_le_siteRadius
    (sites : SiteFamily X n) (x : X) (i : Fin n) :
    ‖(sites x).pts i‖ ≤ siteRadius sites := by sorry
