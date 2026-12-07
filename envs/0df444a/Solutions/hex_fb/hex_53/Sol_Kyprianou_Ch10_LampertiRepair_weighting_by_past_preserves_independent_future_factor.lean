-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.weighting_by_past_preserves_independent_future_factor
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:47:27.030688+00:00
-- url     : https://prove2.me/submissions/88c58a36-d7f2-47e7-9994-7d29e1092748

import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω S D : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace D]
    (P : Measure Ω) [IsFiniteMeasure P] (past : Ω → S) (future : Ω → D)
    (hp : Measurable past) (hf : Measurable future) (hI : IndepFun past future P)
    (w : S → ℝ≥0∞) (hw : Measurable w) :
    (P.withDensity (w ∘ past)).map (fun x => (past x,future x)) =
      ((P.map past).withDensity w).prod (P.map future) := by
  let F (x : Ω) := (past x,future x)
  have hF : Measurable F := hp.prodMk hf
  have E : P.map F = (P.map past).prod (P.map future) :=
    hI.map_prod_eq_prod_map_map hp.aemeasurable hf.aemeasurable
  change (P.withDensity (w ∘ past)).map F = _
  rw [prod_withDensity_left hw, ← E]
  ext B hB
  rw [Measure.map_apply hF hB,withDensity_apply _ (hF hB),withDensity_apply _ hB]
  exact (MeasureTheory.setLIntegral_map hB (hw.comp measurable_fst) hF).symm
