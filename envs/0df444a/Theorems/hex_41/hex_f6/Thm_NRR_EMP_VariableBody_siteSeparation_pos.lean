-- Prove2me | Theorems.hex_41.hex_f6.Thm_NRR_EMP_VariableBody_siteSeparation_pos
-- name    : NRR.EMP.VariableBody.siteSeparation_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:50:16.733134+00:00
-- url     : https://prove2.me/theorems/41f6117a-5db2-508d-b759-033403f1d4c4
-- title:
--   Variable Body: site Separation pos
-- statement:
--   The Variable Body construction uses the site Separation pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L115-L116
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/CompactSiteFamily.lean#L115-L116

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
set_option autoImplicit true
open NRR NRR.Geometry
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}

theorem NRR.EMP.VariableBody.siteSeparation_pos (sites : SiteFamily X n) : 0 < siteSeparation sites := by sorry
