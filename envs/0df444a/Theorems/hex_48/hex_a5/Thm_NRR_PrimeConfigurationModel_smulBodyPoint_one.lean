-- Prove2me | Theorems.hex_48.hex_a5.Thm_NRR_PrimeConfigurationModel_smulBodyPoint_one
-- name    : NRR.PrimeConfigurationModel.smulBodyPoint_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:12:50.793318+00:00
-- url     : https://prove2.me/theorems/48a5854f-8fbd-5f76-8e76-154fe923ac80
-- title:
--   Prime Configuration Model: smul Body Point one
-- statement:
--   The Prime Configuration Model construction uses the smul Body Point one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L45-L49
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L45-L49

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.smulBodyPoint_one
    (M : PrimeConfigurationModel hp)
    (z : BodySpace K A × M.Point) :
    M.smulBodyPoint (1 : PrimeSymmetry hp) z = z := by sorry
