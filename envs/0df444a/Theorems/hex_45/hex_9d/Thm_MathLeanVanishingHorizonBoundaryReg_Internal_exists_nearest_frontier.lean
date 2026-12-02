-- Prove2me | Theorems.hex_45.hex_9d.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_exists_nearest_frontier
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.exists_nearest_frontier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:20:42.617942+00:00
-- url     : https://prove2.me/theorems/459db36d-aea0-5d3f-a206-c743e0fb02da
-- title:
--   Internal: exists nearest frontier
-- statement:
--   An interior point has a nearest point on the frontier, and its boundary distance is the
--   distance to that point.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L80-L91
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L80-L91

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.exists_nearest_frontier {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {x : Ambient d} (hx : x ∈ problem.domain) :
    ∃ z ∈ frontier problem.domain, dist x z = boundaryDistance problem x := by sorry
