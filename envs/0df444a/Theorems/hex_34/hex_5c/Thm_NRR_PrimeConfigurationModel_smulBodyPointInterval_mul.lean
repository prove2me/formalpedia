-- Prove2me | Theorems.hex_34.hex_5c.Thm_NRR_PrimeConfigurationModel_smulBodyPointInterval_mul
-- name    : NRR.PrimeConfigurationModel.smulBodyPointInterval_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:26:52.030218+00:00
-- url     : https://prove2.me/theorems/345c28b1-7a2f-5a9b-bfd4-c49485a5ff53
-- title:
--   Prime Configuration Model: smul Body Point Interval mul
-- statement:
--   The Prime Configuration Model construction uses the smul Body Point Interval mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L65-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L65-L72

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.smulBodyPointInterval_mul
    (M : PrimeConfigurationModel hp)
    (g h : PrimeSymmetry hp)
    (z : (BodySpace K A × M.Point) × SignedInterval) :
    M.smulBodyPointInterval (g * h) z =
      M.smulBodyPointInterval g (M.smulBodyPointInterval h z) := by sorry
