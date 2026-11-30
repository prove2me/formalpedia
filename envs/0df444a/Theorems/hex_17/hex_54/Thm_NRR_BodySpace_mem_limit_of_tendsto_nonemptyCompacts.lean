-- Prove2me | Theorems.hex_17.hex_54.Thm_NRR_BodySpace_mem_limit_of_tendsto_nonemptyCompacts
-- name    : NRR.BodySpace.mem_limit_of_tendsto_nonemptyCompacts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:24:56.658762+00:00
-- url     : https://prove2.me/theorems/17546e30-0f4c-5ecb-9d8d-8d0626a022d3
-- title:
--   Body Space: mem limit of tendsto nonempty Compacts
-- statement:
--   If `x m ∈ C m`, the sets `C m` converge to `C₀` in the Hausdorff hyperspace, and the points
--   `x m` converge to `x₀`, then `x₀ ∈ C₀`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/ConvexClosed.lean#L46-L83
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/ConvexClosed.lean#L46-L83

import Mathlib
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
set_option autoImplicit true
open MeasureTheory Metric Filter Topology EMetric
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {C : ℕ → TopologicalSpace.NonemptyCompacts Plane}
variable {C₀ : TopologicalSpace.NonemptyCompacts Plane}

theorem NRR.BodySpace.mem_limit_of_tendsto_nonemptyCompacts
    {x : ℕ → Plane} {x₀ : Plane}
    (hC : Tendsto C atTop (𝓝 C₀))
    (hx : Tendsto x atTop (𝓝 x₀))
    (hmem : ∀ m, x m ∈ (C m : Set Plane)) :
    x₀ ∈ (C₀ : Set Plane) := by sorry
