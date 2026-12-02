-- Prove2me | Theorems.hex_16.hex_1b.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_exists_boundaryTangentNormal
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.exists_boundaryTangentNormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:21:07.705779+00:00
-- url     : https://prove2.me/theorems/161ba0e4-8cbb-5fb8-8b69-c88430ea3186
-- title:
--   Internal: exists boundary Tangent Normal
-- statement:
--   The tangent normal supplied by `exists_tangent_normal`, bundled with its defining
--   properties.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L581-L585
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L581-L585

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.exists_boundaryTangentNormal {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {z : Ambient d} (hz : z ∈ frontier problem.domain) :
    ∃ n, IsBoundaryTangentNormal problem z n := by sorry
