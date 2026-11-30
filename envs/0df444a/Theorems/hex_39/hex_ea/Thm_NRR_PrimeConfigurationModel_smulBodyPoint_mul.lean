-- Prove2me | Theorems.hex_39.hex_ea.Thm_NRR_PrimeConfigurationModel_smulBodyPoint_mul
-- name    : NRR.PrimeConfigurationModel.smulBodyPoint_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:26:51.301022+00:00
-- url     : https://prove2.me/theorems/39ea60cc-a669-5744-95e0-b78653dca299
-- title:
--   Prime Configuration Model: smul Body Point mul
-- statement:
--   The Prime Configuration Model construction uses the smul Body Point mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L51-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L51-L56

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.smulBodyPoint_mul
    (M : PrimeConfigurationModel hp)
    (g h : PrimeSymmetry hp)
    (z : BodySpace K A × M.Point) :
    M.smulBodyPoint (g * h) z = M.smulBodyPoint g (M.smulBodyPoint h z) := by sorry
