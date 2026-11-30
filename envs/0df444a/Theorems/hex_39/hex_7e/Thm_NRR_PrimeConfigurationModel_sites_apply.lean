-- Prove2me | Theorems.hex_39.hex_7e.Thm_NRR_PrimeConfigurationModel_sites_apply
-- name    : NRR.PrimeConfigurationModel.sites_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:12:47.338365+00:00
-- url     : https://prove2.me/theorems/397efd3d-d14f-5c70-834c-e70caa7beade
-- title:
--   Prime Configuration Model: sites apply
-- statement:
--   The Prime Configuration Model construction uses the sites apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L23-L24
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L23-L24

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.sites_apply (M : PrimeConfigurationModel hp) (x : M.Point) :
    M.sites x = M.toConfig x := by sorry

attribute [defeq] NRR.PrimeConfigurationModel.sites_apply
