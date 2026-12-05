-- Prove2me | Theorems.hex_3a.hex_27.Thm_Kyprianou_Ch08_StageB_resolvent_weighted_lintegral_of_jointMeasurableV1
-- name    : Kyprianou.Ch08.StageB.resolvent_weighted_lintegral_of_jointMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:16:23.029892+00:00
-- url     : https://prove2.me/theorems/3a27cadd-900e-536c-9cf7-ec3f5a309f80
-- title:
--   Integrate a nonnegative joint measurable test against the resolvent
-- statement:
--   Integrate a nonnegative joint measurable test against the resolvent.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.resolvent_weighted_lintegral_of_jointMeasurableV1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (U : Measure ℝ)
    (hX : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hU : IsResolvent P X q U)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g x ∂U) = ∫⁻ t : ℝ≥0,
      ENNReal.ofReal (Real.exp (-q*(t : ℝ))) *
        (∫⁻ w, g (X t w) ∂P) ∂positiveTimeLebesgue := by sorry
