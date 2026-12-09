-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4JointLevelClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:08:26.116954+00:00
-- url     : https://prove2.me/submissions/e546662d-1118-4343-9a79-56695294fbd8

import Theorems.hex_ef.hex_a4.Thm_Renaud2019_Parisian_Bridges_dyadicStrictPassage
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The paid-level inverse of any right-continuous measurable-coordinate
cumulative process is jointly measurable in sample and cash level. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (A : ℝ≥0 → Ω → ℝ)
    (hA : ∀ t, Measurable (A t))
    (hAc : ∀ ω t, ContinuousWithinAt (fun s => A s ω) (Ici t) t) :
    Measurable (fun z : Ω × ℝ => ⨅ (t : ℝ≥0) (_ : z.2 < A t z.1), (t:ℝ≥0∞)) := by
  obtain ⟨T,hm,hT⟩ := Bridges.dyadicStrictPassage
  have hp : Measurable (fun z : Ω × ℝ => (z.2, fun t => A t z.1)) :=
    measurable_snd.prodMk (measurable_pi_lambda _ fun t => (hA t).comp measurable_fst)
  convert hm.comp hp using 1
  funext z
  exact (hT (fun t => A t z.1) (hAc z.1) z.2).symm
