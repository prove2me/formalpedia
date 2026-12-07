-- Prove2me | Theorems.hex_43.hex_ee.Thm_Kyprianou_Ch10_Exercise102Repair_actual_conditioned_escape
-- name    : Kyprianou.Ch10.Exercise102Repair.actual_conditioned_escape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T05:51:52.846138+00:00
-- url     : https://prove2.me/theorems/43ee58f4-e974-58ae-b373-f6a5dcdd3249
-- title:
--   An unbounded conditioned Lévy path tends to infinity
-- statement:
--   The finite-history density is measurable at each rational time. Use the high-to-low return bound to prove escape and extend to every time by right continuity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)

theorem Kyprianou.Ch10.Exercise102Repair.actual_conditioned_escape {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x : Time) (hx : 0 < x)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C)
    (hQ : C.tilted univ ≤ 1)
    (hSafe : ∀ᵐ w ∂C.tilted, Levy.firstStrictNegative X.path w = ⊤)
    (hUnbounded : ∀ᵐ w ∂C.tilted, ∀ b : ℝ, ∃ t : ℝ, 0 ≤ t ∧ b < X.path (Real.toNNReal t) w) :
    ∀ᵐ w ∂C.tilted, Tendsto (fun t : Time => X.path t w) atTop atTop := by sorry
