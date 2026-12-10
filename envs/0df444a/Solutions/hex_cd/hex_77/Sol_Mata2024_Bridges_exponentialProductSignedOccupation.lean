-- Prove2me | solution 1 for Mata2024.Bridges.exponentialProductSignedOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:44:47.67814+00:00
-- url     : https://prove2.me/submissions/9a7fbffe-e54b-4d44-b753-9d2574932845

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {U : Type} [MeasurableSpace U] (ν : Measure U) [SFinite ν]
    (q r : ℝ) (hr : 0 < r)
    (g : ℝ≥0×U → ℝ) (hg : Measurable g)
    (h : Integrable (fun z : ℝ≥0×U => Real.exp (-q*(z.1:ℝ))*g z)
      (((expMeasure r).map Real.toNNReal).prod ν)) :
    Integrable (fun z : ℝ×U => Real.exp (-(q+r)*z.1)*g (z.1.toNNReal,z.2))
      ((volume.restrict (Ici (0:ℝ))).prod ν) ∧
    (∫ z : ℝ≥0×U,Real.exp (-q*(z.1:ℝ))*g z ∂((expMeasure r).map Real.toNNReal).prod ν) =
      r*(∫ u, (∫ t in Ici (0:ℝ),Real.exp (-(q+r)*t)*g (t.toNNReal,u)) ∂ν) := by
  let E := expMeasure r
  letI : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure hr
  let X (z : ℝ×U) := (z.1.toNNReal,z.2)
  have hmX : Measurable X := (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  let f (z : ℝ≥0×U) := Real.exp (-q*(z.1:ℝ))*g z
  let k (z : ℝ×U) := Real.exp (-(q+r)*z.1)*g (z.1.toNNReal,z.2)
  let μ : Measure (ℝ×U) := volume.prod ν
  let T : Set (ℝ×U) := Ici (0:ℝ) ×ˢ univ
  have hmT : MeasurableSet T := measurableSet_Ici.prod MeasurableSet.univ
  have hE : E.prod ν = μ.withDensity (fun z => exponentialPDF r z.1) :=
    prod_withDensity_left (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r))
  have hM : ((E.map Real.toNNReal).prod ν) = (E.prod ν).map X := by
    calc
      _ = ((E.map Real.toNNReal).prod (ν.map id)) := by rw [Measure.map_id]
      _ = _ := Measure.map_prod_map E ν measurable_real_toNNReal measurable_id
  have hf : Measurable f :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_coe_nnreal_real.comp measurable_fst))).mul hg
  have hK : Measurable (fun z : ℝ×U => exponentialPDF r z.1) :=
    (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r)).comp measurable_fst
  have hF : ∀ᵐ z : ℝ×U ∂μ, exponentialPDF r z.1 < ⊤ :=
    Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hS (z : ℝ×U) : (exponentialPDF r z.1).toReal • f (X z) = T.indicator (fun z => r*k z) z := by
    by_cases hz : 0 ≤ z.1
    · have hT : z ∈ T := ⟨hz,mem_univ _⟩
      rw [indicator_of_mem hT,exponentialPDF_of_nonneg hz,ENNReal.toReal_ofReal
        (mul_nonneg hr.le (Real.exp_nonneg _))]
      simp only [f,k,X,Real.coe_toNNReal _ hz,smul_eq_mul]
      have hq : -(q+r)*z.1 = -(r*z.1) + -q*z.1 := by ring
      rw [hq,Real.exp_add]
      ring
    · have hT : z ∉ T := fun h => hz h.1
      rw [indicator_of_notMem hT,exponentialPDF_of_neg (lt_of_not_ge hz),ENNReal.toReal_zero,zero_smul]
  have hInt : Integrable (f ∘ X) (E.prod ν) := by
    rw [hM] at h
    exact h.comp_measurable hmX
  rw [hE,integrable_withDensity_iff_integrable_smul' hK hF] at hInt
  simp_rw [Function.comp_def,hS] at hInt
  have hInt' : Integrable (fun z => r*k z) (μ.restrict T) := (integrable_indicator_iff hmT).mp hInt
  have hInt'' : Integrable k (μ.restrict T) := by
    have H := hInt'.const_mul r⁻¹
    simpa only [← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] using H
  have he : μ.restrict T = (volume.restrict (Ici (0:ℝ))).prod ν :=
    (Measure.restrict_prod_eq_prod_univ (Ici (0:ℝ))).symm
  rw [he] at hInt''
  refine ⟨hInt'',?_⟩
  change (∫ z,f z ∂((E.map Real.toNNReal).prod ν)) = _ 
  -- Move the density to ordinary Lebesgue measure, retaining the positive half-line.
  rw [hM,integral_map hmX.aemeasurable hf.aestronglyMeasurable,hE,
    integral_withDensity_eq_integral_toReal_smul hK hF]
  simp_rw [hS]
  rw [integral_indicator hmT,integral_const_mul,he,integral_prod_symm k hInt'']
