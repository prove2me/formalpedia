-- Prove2me | Theorems.hex_0b.hex_fe.Thm_Noba2021_Bridges_selectedBarrierSpecification
-- name    : Noba2021.Bridges.selectedBarrierSpecification
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:09:32.476929+00:00
-- url     : https://prove2.me/theorems/0bfed045-aed3-5998-86fe-f9265396fb88
-- title:
--   Specification of the selected double barrier
-- statement:
--   Existence of a policy satisfying the two barrier support conditions gives those same conditions for the policy selected by the benchmark.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory Noba2021
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.selectedBarrierSpecification {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x : ℝ)
    (h : ∃ π : Policy Ω, IsBarrier M a x π) :
    IsBarrier M a x (barrier M a x) := by sorry
