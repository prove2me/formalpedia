-- Prove2me | Theorems.hex_40.hex_1e.Thm_NRR_PrimeConfigurationModel_continuous_smulBodyPoint
-- name    : NRR.PrimeConfigurationModel.continuous_smulBodyPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:26:58.661281+00:00
-- url     : https://prove2.me/theorems/401ef236-9410-5ba0-8aa9-8de8531d5a29
-- title:
--   Prime Configuration Model: continuous smul Body Point
-- statement:
--   The Prime Configuration Model construction uses the continuous smul Body Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L74-L77
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ModelSites.lean#L74-L77

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.continuous_smulBodyPoint
    (M : PrimeConfigurationModel hp) (g : PrimeSymmetry hp) :
    Continuous (M.smulBodyPoint (K := K) (A := A) g) := by sorry
