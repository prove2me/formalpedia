-- Prove2me | Theorems.hex_21.hex_1d.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_exists_tangent_normal
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.exists_tangent_normal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:20:42.958537+00:00
-- url     : https://prove2.me/theorems/211dbdd7-f6c5-53fa-be5e-5046815ce8ec
-- title:
--   Internal: exists tangent normal
-- statement:
--   At every frontier point the two tangent-ball centers determine a common inward unit normal.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L94-L136
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L94-L136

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.exists_tangent_normal {d : ℕ} {params : OperatorParameters d}
    (problem : BoundaryProblem params) {z : Ambient d} (hz : z ∈ frontier problem.domain) :
    ∃ n : Ambient d, ‖n‖ = 1 ∧
      ball (z + problem.ballRadius • n) problem.ballRadius ⊆ problem.domain ∧
      ball (z - problem.ballRadius • n) problem.ballRadius ⊆ problem.domainᶜ := by sorry
