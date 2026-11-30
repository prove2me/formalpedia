-- Prove2me | Theorems.hex_1b.hex_11.Thm_NRR_BodySpace_eventually_mem_iff_of_not_mem_frontier
-- name    : NRR.BodySpace.eventually_mem_iff_of_not_mem_frontier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:43:24.350321+00:00
-- url     : https://prove2.me/theorems/1b110c82-cbdb-5d7c-8f49-3c05a036ebf4
-- title:
--   Body Space: eventually mem iff of not mem frontier
-- statement:
--   **Frontier-complement equivalence** on `BodySpace K A`: off the frontier of the limit body,
--   membership in the approximating bodies eventually agrees with membership in the limit body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PositiveArea.lean#L129-L138
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PositiveArea.lean#L129-L138

import Mathlib
import Definitions.hex_76.hex_d8.Def_NRR_BodySpace_Compactness
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Theorems.hex_32.hex_57.Thm_NRR_ConvexSubbody_eventually_mem_iff_of_not_mem_frontier

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}

theorem NRR.BodySpace.eventually_mem_iff_of_not_mem_frontier
    {α : Type*} {l : Filter α}
    {C : α → BodySpace K A} {C₀ : BodySpace K A}
    (hC : Tendsto C l (𝓝 C₀))
    {x : Plane} (hx : x ∉ frontier (C₀.body : Set Plane)) :
    ∀ᶠ a in l,
      (x ∈ ((C a).body : Set Plane) ↔
       x ∈ (C₀.body : Set Plane)) := by sorry
