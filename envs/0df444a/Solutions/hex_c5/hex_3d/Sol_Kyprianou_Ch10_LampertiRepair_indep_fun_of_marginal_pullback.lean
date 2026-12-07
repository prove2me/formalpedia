-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.indep_fun_of_marginal_pullback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:27:25.674138+00:00
-- url     : https://prove2.me/submissions/1e7abdd5-ea30-4c1e-83d0-8f97d72fbf53

import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
theorem solution
    {Ω D S V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace S] [MeasurableSpace V]
    (P : Measure Ω) (R : Measure D) [IsFiniteMeasure P] [IsFiniteMeasure R] (p : Ω → D)
    (hp : Measurable p) (hR : P.map p = R)
    (f : D → S) (g : D → V) (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g R) : IndepFun (f ∘ p) (g ∘ p) P := by
  have H := h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  apply (indepFun_iff_map_prod_eq_prod_map_map (hf.comp hp).aemeasurable (hg.comp hp).aemeasurable).2
  have Ef : P.map (f ∘ p) = R.map f := by rw [← hR,Measure.map_map hf hp]
  have Eg : P.map (g ∘ p) = R.map g := by rw [← hR,Measure.map_map hg hp]
  have Efg : P.map ((fun d => (f d,g d)) ∘ p) = R.map (fun d => (f d,g d)) := by
    rw [← hR,Measure.map_map (hf.prodMk hg) hp]
  change P.map ((fun d => (f d,g d)) ∘ p) = (P.map (f ∘ p)).prod (P.map (g ∘ p))
  rw [Efg,Ef,Eg]
  exact H
