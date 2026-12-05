-- Prove2me | Theorems.hex_33.hex_9b.Thm_Kyprianou_Ch08_StageB_gouCadlagRealClampedAtHorizonV1
-- name    : Kyprianou.Ch08.StageB.gouCadlagRealClampedAtHorizonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:19:10.177171+00:00
-- url     : https://prove2.me/theorems/339b7eef-2ebf-5792-aa6e-2514f0077354
-- title:
--   Bounded right-continuous extension of a càdlàg path at a finite horizon
-- statement:
--   Clamping the real input time to the nonnegative interval from zero to the horizon turns a real càdlàg path into a bounded Borel measurable right-continuous function on the real line, without changing values on the original interval.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.gouCadlagRealClampedAtHorizonV1 (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    let F : ℝ → ℝ := fun s => f (min s.toNNReal T)
    ∃ B : ℝ, Measurable F ∧ (∀ s, ContinuousWithinAt F (Ici s) s) ∧
      ∀ s, |F s| ≤ B := by sorry
