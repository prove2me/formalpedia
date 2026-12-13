-- Prove2me | solution 1 for RefractedLevy2010.Bridges.exitValueMinSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:45:48.529747+00:00
-- url     : https://prove2.me/submissions/96881643-5a72-4cef-9df8-807c6bb9f2b5

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal Classical
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (q : ℝ) (hq : 0 ≤ q) (S T : Ω → ℝ≥0∞) (hS : Measurable S) (hT : Measurable T)
    (htie : ∀ᵐ ω ∂P, S ω = T ω → T ω = ⊤) :
    exitValue P q (fun ω => min (S ω) (T ω)) univ =
      exitValue P q S {ω | S ω < T ω} + exitValue P q T {ω | T ω < S ω} := by
  let f (ω : Ω) := if S ω < T ω ∧ S ω < ⊤ then Real.exp (-q*(S ω).toReal) else 0
  let g (ω : Ω) := if T ω < S ω ∧ T ω < ⊤ then Real.exp (-q*(T ω).toReal) else 0
  have hm (A B : Ω → ℝ≥0∞) (hA : Measurable A) (hB : Measurable B) :
      Integrable (fun ω => if A ω < B ω ∧ A ω < ⊤ then Real.exp (-q*(A ω).toReal) else 0) P := by
    refine (integrable_const (1 : ℝ)).mono'
      (((measurable_const.mul hA.ennreal_toReal).exp).ite
        ((measurableSet_lt hA hB).inter (measurableSet_lt hA measurable_const))
         measurable_const).aestronglyMeasurable ?_
    apply Eventually.of_forall
    intro ω
    split
    · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ENNReal.toReal_nonneg)
    · simp
  unfold exitValue
  simp only [mem_univ,true_and,mem_setOf_eq]
  change _ = (∫ ω,f ω ∂P)+(∫ ω,g ω ∂P)
  rw [← integral_add (hm S T hS hT) (hm T S hT hS)]
  apply integral_congr_ae
  filter_upwards [htie] with ω ht
  rcases lt_trichotomy (S ω) (T ω) with h|h|h
  · have h' := h.trans_le le_top
    simp [f,g,min_eq_left h.le,h,h',h.not_gt]
  · have h' := ht h
    simp [f,g,h,h']
  · have h' := h.trans_le le_top
    simp [f,g,min_eq_right h.le,h,h',h.not_gt]
