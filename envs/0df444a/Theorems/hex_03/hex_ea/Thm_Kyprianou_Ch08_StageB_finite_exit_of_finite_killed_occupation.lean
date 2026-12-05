-- Prove2me | Theorems.hex_03.hex_ea.Thm_Kyprianou_Ch08_StageB_finite_exit_of_finite_killed_occupation
-- name    : Kyprianou.Ch08.StageB.finite_exit_of_finite_killed_occupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:24:48.812479+00:00
-- url     : https://prove2.me/theorems/03ea3de6-f195-5997-935a-66a8b9e9b92f
-- title:
--   Finite undiscounted killed occupation forces almost-sure exit
-- statement:
--   On an infinite calendar, a finite total survival occupation implies that the actual process exits almost surely.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set MeasureTheory
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.finite_exit_of_finite_killed_occupation {Ω T : Type} [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) (μ : Measure T) (hμ : μ univ = ⊤)
    (t : T → ℝ≥0) (τ : Ω → ℝ≥0∞)
    (hfin : (∫⁻ u, P {w | (t u : ℝ≥0∞) < τ w} ∂μ) < ⊤) :
    ∀ᵐ w ∂P, τ w ≠ ⊤ := by sorry
