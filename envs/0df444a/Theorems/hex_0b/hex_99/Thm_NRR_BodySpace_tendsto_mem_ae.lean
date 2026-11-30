-- Prove2me | Theorems.hex_0b.hex_99.Thm_NRR_BodySpace_tendsto_mem_ae
-- name    : NRR.BodySpace.tendsto_mem_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:43:37.960245+00:00
-- url     : https://prove2.me/theorems/0b9950cf-9f5f-520b-bd63-7dc33557d4a1
-- title:
--   Body Space: tendsto mem ae
-- statement:
--   **Almost-everywhere indicator convergence** on `BodySpace K A`: along a Hausdorff-convergent
--   family the `0/1` carrier indicators converge pointwise almost everywhere.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PositiveArea.lean#L142-L153
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PositiveArea.lean#L142-L153

import Mathlib
import Definitions.hex_76.hex_d8.Def_NRR_BodySpace_Compactness
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.BodySpace.tendsto_mem_ae
    {α : Type*} {l : Filter α}
    {C : α → BodySpace K A} {C₀ : BodySpace K A}
    (hC : Tendsto C l (𝓝 C₀)) :
    ∀ᵐ x ∂volume,
      Tendsto
        (fun a =>
          ((C a).body : Set Plane).indicator (fun _ => (1 : ℝ)) x)
        l
        (𝓝
          ((C₀.body : Set Plane).indicator (fun _ => (1 : ℝ)) x)) := by sorry
