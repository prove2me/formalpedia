-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.atomless_zero_insertion_preserves_all_marginals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:11:02.515746+00:00
-- url     : https://prove2.me/submissions/2caa102c-1288-4e57-ac6a-6c83b7274a19

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability)

private noncomputable def ν := expMeasure (1 : ℝ)

private theorem eProb : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure zero_lt_one

private theorem eAtom (a : ℝ) : ν {a} = 0 := by
  rw [ν, expMeasure,gammaMeasure,withDensity_apply _ (measurableSet_singleton _)]
  simp

private theorem ePos : ν (Ioi 0) = 1 := by
  letI := eProb
  letI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := eProb
  have h := cdf_expMeasure_eq (zero_lt_one : (0 : ℝ) < 1) 0
  rw [cdf_eq_real] at h
  have hzero : ν (Iic 0) = 0 := by
    have h' := congrArg ENNReal.ofReal h
    simpa [ν,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using h'
  rw [← compl_Iic,measure_compl measurableSet_Iic (measure_ne_top _ _),hzero,tsub_zero]
  simp

private noncomputable def insertPositiveRandomZero {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) : CSBPRaw (Ω × ℝ) where
  process t p := if (0 : ℝ) < p.2 ∧ p.2 = (t : ℝ) then 0 else Y.process t p.1
  law x := (Y.law x).prod ν
  probability x := by
    letI := eProb
    letI := Y.probability x
    infer_instance
  measurable_coordinate t :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_eq_fun measurable_snd measurable_const))
      measurable_const ((Y.measurable_coordinate t).comp measurable_fst)
  starts_at x := by
    letI := eProb
    have h : {p : Ω × ℝ | (if (0 : ℝ) < p.2 ∧ p.2 = ((0 : Time) : ℝ)
        then (0 : Mass) else Y.process 0 p.1) = (x : Mass)} =
        ({w | Y.process 0 w = (x : Mass)} ×ˢ (univ : Set ℝ)) := by
      ext p
      by_cases hp : p.2 = 0 <;> simp [hp]
    change (Y.law x).prod ν _ = 1
    rw [h,Measure.prod_prod,Y.starts_at,measure_univ,one_mul]

private theorem modLaplace {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (x t θ : Time) : laplace (insertPositiveRandomZero Y) x t θ = laplace Y x t θ := by
  letI := eProb
  letI := Y.probability x
  let μ := (Y.law x).prod ν
  have hn : ∀ᵐ p ∂μ, p.2 ≠ (t : ℝ) := by
    rw [ae_iff]
    have he : {p : Ω × ℝ | ¬ p.2 ≠ (t : ℝ)} = (univ : Set Ω) ×ˢ {(t : ℝ)} := by ext; simp
    rw [he,show μ = (Y.law x).prod ν from rfl,Measure.prod_prod,eAtom,mul_zero]
  let f := fun p : Ω × ℝ => expNegMass θ (Y.process t p.1)
  have hE : Measurable (expNegMass θ) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  have hf : Measurable f := hE.comp ((Y.measurable_coordinate t).comp measurable_fst)
  unfold laplace
  calc
    _ = ∫⁻ p, f p ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hn] with p hp
      simp [insertPositiveRandomZero,f,hp]
    _ = _ := by
      rw [show μ = (Y.law x).prod ν from rfl, lintegral_prod _ hf.aemeasurable]
      simp [f]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hY : HasIdentifiedMechanism Y T) :
    ∃ V : CSBPRaw (Ω × ℝ), HasIdentifiedMechanism V T ∧
      (∀ x t θ : Time, laplace V x t θ = laplace Y x t θ) ∧
      (∀ x : Time, extinctionProbability V x = 1) := by
  let V := insertPositiveRandomZero Y
  obtain ⟨u,hu,hL⟩ := hY
  refine ⟨V,⟨u,hu,fun x t θ => (modLaplace Y x t θ).trans (hL x t θ)⟩,
    modLaplace Y,?_⟩
  intro x
  letI := eProb
  letI := Y.probability x
  have hsubset : (univ : Set Ω) ×ˢ Ioi (0 : ℝ) ⊆ {p | extinction V p < ⊤} := by
    intro p hp
    have hz : (0 : ℝ) < p.2 := hp.2
    let t := Real.toNNReal p.2
    have ht : 0 < t := Real.toNNReal_pos.mpr hz
    have hMem : (t : Mass) ∈ {v : Mass | v ≠ ⊤ ∧ 0 < v ∧ V.process v.toNNReal p = 0} := by
      simp only [mem_ofPred_eq,ENNReal.coe_pos,ENNReal.toNNReal_coe]
      exact ⟨ENNReal.coe_ne_top,ht,by simp [V,insertPositiveRandomZero,hz,t,Real.coe_toNNReal _ hz.le]⟩
    exact lt_of_le_of_lt (sInf_le hMem) ENNReal.coe_lt_top
  apply le_antisymm (by change (Y.law x).prod ν _ ≤ 1; exact prob_le_one) _
  have H := measure_mono (μ := (Y.law x).prod ν) hsubset
  change 1 ≤ (Y.law x).prod ν {p | extinction V p < ⊤}
  simpa only [Measure.prod_prod,measure_univ,ePos,one_mul] using H
