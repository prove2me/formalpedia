-- Prove2me | Theorems.hex_46.hex_6d.Thm_NRR_PrimeConfigurationModel_continuous_childTestMap
-- name    : NRR.PrimeConfigurationModel.continuous_childTestMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:14:49.574807+00:00
-- url     : https://prove2.me/theorems/466d1664-e81e-5afb-a2d0-863ded49efc8
-- title:
--   Prime Configuration Model: continuous child Test Map
-- statement:
--   The Prime Configuration Model construction uses the continuous child Test Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildTestMap.lean#L27-L32
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/ChildTestMap.lean#L27-L32

import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.continuous_childTestMap
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    Continuous (M.childTestMap hA φ) := by sorry
