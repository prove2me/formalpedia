-- Prove2me | Theorems.hex_27.hex_04.Thm_MathLeanVanishingHorizonBoundaryReg_Internal_norm_sub_radius_le_infDist_of_ball_subset_compl
-- name    : MathLeanVanishingHorizonBoundaryReg.Internal.norm_sub_radius_le_infDist_of_ball_subset_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T16:20:46.240642+00:00
-- url     : https://prove2.me/theorems/2704470e-adc2-5e87-aabd-3749ecf54920
-- title:
--   Internal: norm sub radius le inf Dist of ball subset compl
-- statement:
--   The Internal construction uses the norm sub radius le inf Dist of ball subset compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L163-L178
-- source:
--   https://github.com/philipp-svinger/Math_Lean_Palomar_Vanishing-Horizon-Boundary-Reg/blob/b90e5cc8ac0d36dfedd84cbfe517acc58cbc1a4a/MathLeanVanishingHorizonBoundaryReg/Internal/Foundation/DomainGeometry.lean#L163-L178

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

theorem MathLeanVanishingHorizonBoundaryReg.Internal.norm_sub_radius_le_infDist_of_ball_subset_compl {d : ℕ}
    {s : Set (Ambient d)} {c y : Ambient d} {r : ℝ} (hs : s.Nonempty)
    (hball : ball c r ⊆ sᶜ) :
    r - ‖y - c‖ ≤ infDist y s := by sorry
