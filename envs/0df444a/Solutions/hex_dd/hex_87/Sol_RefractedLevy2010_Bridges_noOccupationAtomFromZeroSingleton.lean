-- Prove2me | solution 1 for RefractedLevy2010.Bridges.noOccupationAtomFromZeroSingleton
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:31:42.118255+00:00
-- url     : https://prove2.me/submissions/d7da04eb-3731-4db8-9ff9-01cbeab2b3f0

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U) (q a : ℝ)
    (hzero : occupation P U q (fun _ => ⊤) {a} = 0) :
    NoOccupationAtom P U a := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f : Ω × ℝ → ℝ≥0∞ := fun z =>
    if U z.2.toNNReal z.1 = a then ENNReal.ofReal (Real.exp (-q*z.2)) else 0
  have hu : Measurable (fun z : Ω × ℝ => U z.2.toNNReal z.1) :=
    hU.1.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hm : Measurable f :=
    ((measurable_const.mul measurable_snd).exp.ennreal_ofReal).ite
      (measurableSet_eq_fun hu measurable_const) measurable_const
  have hz : ∫⁻ w, (∫⁻ t, f (w,t) ∂μ) ∂P = 0 := by
    simpa only [occupation, f, mem_singleton_iff, ENNReal.ofReal_lt_top, and_true] using hzero
  have ha : ∀ᵐ w ∂P, ∀ᵐ t ∂μ, U t.toNNReal w ≠ a := by
    have step1 := (lintegral_eq_zero_iff hm.lintegral_prod_right').mp hz
    filter_upwards [step1] with w hw
    have hws : Measurable (fun t : ℝ => f (w,t)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have step2 := (lintegral_eq_zero_iff hws).mp hw
    filter_upwards [step2] with t ht
    intro he
    have hh : ENNReal.ofReal (Real.exp (-q*t)) = 0 := by simpa [f, he] using ht
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hh
  have hb : ∀ᵐ t ∂μ, ∀ᵐ w ∂P, U t.toNNReal w ≠ a :=
    (Measure.ae_ae_comm ((measurableSet_eq_fun hu measurable_const).compl)).mp ha
  exact hb.mono fun t ht => by simpa only [not_ne_iff] using (ae_iff.mp ht)
