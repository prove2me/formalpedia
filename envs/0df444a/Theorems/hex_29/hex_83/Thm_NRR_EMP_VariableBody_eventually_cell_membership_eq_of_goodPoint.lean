-- Prove2me | Theorems.hex_29.hex_83.Thm_NRR_EMP_VariableBody_eventually_cell_membership_eq_of_goodPoint
-- name    : NRR.EMP.VariableBody.eventually_cell_membership_eq_of_goodPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:31:16.771133+00:00
-- url     : https://prove2.me/theorems/29834139-495a-5422-98bf-6117f9c84105
-- title:
--   Variable Body: eventually cell membership eq of good Point
-- statement:
--   **Eventual membership equivalence at a good point.** If `x` avoids the frontier of the limiting
--   parent body and all limiting off-diagonal walls, then eventually along the filter, membership of `x`
--   in the moving cell agrees with membership in the limiting cell.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/IndicatorStability.lean#L47-L115
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/IndicatorStability.lean#L47-L115

import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_30.hex_7e.Def_NRR_EMP_VariableBody_IndicatorStability
set_option autoImplicit true
open MeasureTheory Filter Topology
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
set_option maxHeartbeats 1000000
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)

theorem NRR.EMP.VariableBody.eventually_cell_membership_eq_of_goodPoint
    {α : Type*} {l : Filter α}
    {C : α → BodySpace K A} {C₀ : BodySpace K A}
    {s : α → Config n} {s₀ : Config n}
    {w : α → Fin n → ℝ} {w₀ : Fin n → ℝ}
    (hC : Tendsto C l (𝓝 C₀))
    (hs : Tendsto s l (𝓝 s₀))
    (hw : Tendsto w l (𝓝 w₀))
    (i : Fin n) (x : Plane)
    (hxParent : x ∉ frontier (C₀.body : Set Plane))
    (hxWalls :
      ∀ j : {j : Fin n // j ≠ i},
        ⟪sepNormal s₀ i j.1, x⟫ ≠ sepOffset s₀ w₀ i j.1) :
    ∀ᶠ a in l,
      (x ∈ cellSet hA (C a) (s a) (w a) i ↔
       x ∈ cellSet hA C₀ s₀ w₀ i) := by sorry
