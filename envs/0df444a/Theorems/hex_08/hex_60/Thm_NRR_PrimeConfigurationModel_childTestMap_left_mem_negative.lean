-- Prove2me | Theorems.hex_08.hex_60.Thm_NRR_PrimeConfigurationModel_childTestMap_left_mem_negative
-- name    : NRR.PrimeConfigurationModel.childTestMap_left_mem_negative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:18:22.839312+00:00
-- url     : https://prove2.me/theorems/0860dfc5-bd97-5023-bc89-db4e16cf89d0
-- title:
--   Prime Configuration Model: child Test Map left mem negative
-- statement:
--   The Prime Configuration Model construction uses the child Test Map left mem negative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L63-L70
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/BoundaryOrthants.lean#L63-L70

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}
variable {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.childTestMap_left_mem_negative
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ))))
    (C : BodySpace K A) (x : M.Point) :
    M.childTestMap hA φ ((C, x), SignedInterval.left) ∈ negativeOrthant p := by sorry
