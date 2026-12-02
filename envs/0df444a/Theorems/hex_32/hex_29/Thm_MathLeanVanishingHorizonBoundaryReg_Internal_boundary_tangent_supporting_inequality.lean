-- Prove2me | Theorems.hex_32.hex_29.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_boundary_tangent_supporting_inequality
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.boundary_tangent_supporting_inequality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:21:06.984151+00:00
-- url     : https://prove2.me/theorems/3229e781-79c3-532d-a7f2-4bb1301c42f6
-- title:
--   Internal: boundary tangent supporting inequality
-- statement:
--   The tangent balls give the quadratic supporting-plane estimate at every other boundary
--   point.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L530-L577
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L530-L577

import Definitions.hex_59.hex_f9.Def_MathLeanVanishingHorizonBoundaryReg_Interface_Definitions
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Definitions.hex_d0.hex_9d.Def_MathLeanVanishingHorizonBoundaryReg_Internal_Foundation_DomainGeometry
set_option autoImplicit true
open Metric MeasureTheory Set Topology
open scoped InnerProductSpace
open MathLeanVanishingHorizonBoundaryReg MathLeanVanishingHorizonBoundaryReg.Internal

theorem MathLeanVanishingHorizonBoundaryReg.Internal.boundary_tangent_supporting_inequality {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {z w n : Ambient d}
    (hn : IsBoundaryTangentNormal problem z n) (hw : w ∈ frontier problem.domain) :
    |⟪w - z, n⟫_ℝ| ≤ ‖w - z‖ ^ 2 / (2 * problem.ballRadius) := by sorry
