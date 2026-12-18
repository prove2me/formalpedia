-- Prove2me | solution 1 for SelectionBiasReg.proposition_5_2
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:13:36.161882+00:00
-- url     : https://prove2.me/submissions/38adb92e-c10f-48fa-85f2-35da92db80fc

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical

open MeasureTheory ProbabilityTheory SelectionBiasReg

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {d : ℕ} (X : Ω → Rd d) (Z₁ Z₂ : Ω → ℝ) (hM : HeckmanNoise P X Z₁ Z₂) (v w : Rd d)
    (ρ σ σ' : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (hσ : 0 < σ) (hσ' : 0 < σ') :
    IsCondProbVersion P
      {ω | 0 < inner ℝ v (X ω) + σ' * (ρ * Z₁ ω + Real.sqrt (1 - ρ ^ 2) * Z₂ ω)}
      (fun ω => (X ω, inner ℝ w (X ω) + σ * Z₁ ω))
      (fun p => heckmanSelector v w ρ σ σ' p.1 p.2) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hsqrt : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr h1ρ
  let V : Ω → Rd d × ℝ := fun ω => (X ω, inner ℝ w (X ω) + σ * Z₁ ω)
  let h : Rd d × ℝ → ℝ := fun p =>
    (inner ℝ v p.1 / σ' + ρ * (p.2 - inner ℝ w p.1) / σ) / Real.sqrt (1 - ρ ^ 2)
  have hV_meas : Measurable V :=
    hM.measurable_X.prodMk (((innerSL ℝ w).continuous.measurable.comp hM.measurable_X).add
      (measurable_const.mul hM.measurable_Z₁))
  have hh_meas : Measurable h := by
    refine (((((innerSL ℝ v).continuous.measurable.comp measurable_fst).div_const σ').add
      ((measurable_const.mul (measurable_snd.sub
        ((innerSL ℝ w).continuous.measurable.comp measurable_fst))).div_const σ))).div_const _
  -- Joint law of (X, (Z₁, Z₂)) is the product measure
  have h_joint3 : P.map (fun ω => (X ω, (Z₁ ω, Z₂ ω))) =
      (P.map X).prod ((P.map Z₁).prod (P.map Z₂)) := by
    have h1 : P.map (fun ω => (X ω, (Z₁ ω, Z₂ ω))) =
        (P.map X).prod (P.map (fun ω => (Z₁ ω, Z₂ ω))) :=
      hM.indep_X.map_prod_eq_prod_map_map hM.measurable_X.aemeasurable
        (hM.measurable_Z₁.prodMk hM.measurable_Z₂).aemeasurable
    have h2 : P.map (fun ω => (Z₁ ω, Z₂ ω)) = (P.map Z₁).prod (P.map Z₂) :=
      hM.indep_Z.map_prod_eq_prod_map_map hM.measurable_Z₁.aemeasurable hM.measurable_Z₂.aemeasurable
    rw [h1, h2]
  -- Hence V and Z₂ are independent: P.map (V, Z₂) = (P.map V).prod (P.map Z₂)
  have h_jointVZ : P.map (fun ω => (V ω, Z₂ ω)) = (P.map V).prod (P.map Z₂) := by
    let ψ : Rd d × ℝ → Rd d × ℝ := fun p => (p.1, inner ℝ w p.1 + σ * p.2)
    have hψ_meas : Measurable ψ :=
      measurable_fst.prodMk (((innerSL ℝ w).continuous.measurable.comp measurable_fst).add
        (measurable_const.mul measurable_snd))
    let φ : Rd d × (ℝ × ℝ) → (Rd d × ℝ) × ℝ := fun p => (ψ (p.1, p.2.1), p.2.2)
    have hφ_meas : Measurable φ :=
      (hψ_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    have h_lhs : P.map (fun ω => (V ω, Z₂ ω)) =
        (P.map (fun ω => (X ω, (Z₁ ω, Z₂ ω)))).map φ := by
      rw [Measure.map_map hφ_meas (hM.measurable_X.prodMk (hM.measurable_Z₁.prodMk hM.measurable_Z₂))]
      rfl
    have hXZ1_indep : IndepFun X Z₁ P :=
      hM.indep_X.comp measurable_id measurable_fst
    have hXZ1 : P.map (fun ω => (X ω, Z₁ ω)) = (P.map X).prod (P.map Z₁) :=
      hXZ1_indep.map_prod_eq_prod_map_map hM.measurable_X.aemeasurable hM.measurable_Z₁.aemeasurable
    have h_V_map : P.map V = ((P.map X).prod (P.map Z₁)).map ψ := by
      rw [← hXZ1, Measure.map_map hψ_meas (hM.measurable_X.prodMk hM.measurable_Z₁)]
      rfl
    have : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hM.measurable_X.aemeasurable
    have : IsProbabilityMeasure (P.map Z₁) := Measure.isProbabilityMeasure_map hM.measurable_Z₁.aemeasurable
    have : IsProbabilityMeasure (P.map Z₂) := Measure.isProbabilityMeasure_map hM.measurable_Z₂.aemeasurable
    have : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV_meas.aemeasurable
    rw [h_lhs, h_joint3]
    symm
    refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply hφ_meas (hs.prod ht)]
    rw [Measure.prod_apply ((hs.prod ht).preimage hφ_meas)]
    have h_slice : ∀ x : Rd d, ((P.map Z₁).prod (P.map Z₂)) (Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t))) =
        (P.map Z₁) {z₁ : ℝ | ψ (x, z₁) ∈ s} * (P.map Z₂) t := by
      intro x
      have hm1 : Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t)) = {z₁ : ℝ | ψ (x, z₁) ∈ s} ×ˢ t := by
        ext p; simp [φ, Set.mem_prod]
      rw [hm1, Measure.prod_prod]
    simp_rw [h_slice]
    rw [lintegral_mul_const' _ _ (measure_ne_top _ _)]
    congr 1
    rw [h_V_map, Measure.map_apply hψ_meas hs, Measure.prod_apply (hs.preimage hψ_meas)]
    rfl
  -- Gaussian symmetry: (gaussianReal 0 1) {z₂ | -z₂ < t} = ENNReal.ofReal (Phi t)
  have hgauss_neg : ∀ t : ℝ, (gaussianReal 0 1) {z₂ : ℝ | -z₂ < t} = ENNReal.ofReal (Phi t) := by
    intro t
    have hsymm : (gaussianReal 0 1).map (fun x : ℝ => -1 * x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_const_mul (-1)]
      simp
    have hset : {z₂ : ℝ | -z₂ < t} = (fun x : ℝ => -1 * x) ⁻¹' Set.Iio t := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; constructor <;> intro h <;> linarith
    rw [hset, ← Measure.map_apply (measurable_const_mul (-1)) measurableSet_Iio, hsymm]
    have hnoatom : (gaussianReal 0 1) {t} = 0 := by
      rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (measurableSet_singleton t)]
      simp
    have hIic : (gaussianReal 0 1) (Set.Iio t) = (gaussianReal 0 1) (Set.Iic t) := by
      have hsplit : Set.Iic t = Set.Iio t ∪ {t} := (Set.Iio_union_right (a := t)).symm
      rw [hsplit]
      rw [measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton t),
          hnoatom, add_zero]
    rw [hIic, Phi, cdf_eq_real, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  -- Main proof of IsCondProbVersion
  intro B hB
  have hE_eq : {ω | 0 < inner ℝ v (X ω) + σ' * (ρ * Z₁ ω + Real.sqrt (1 - ρ ^ 2) * Z₂ ω)} ∩ V ⁻¹' B =
      (fun ω => (V ω, Z₂ ω)) ⁻¹' {q : (Rd d × ℝ) × ℝ | q.1 ∈ B ∧ -q.2 < h q.1} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    have h_alg : inner ℝ v (X ω) + σ' * (ρ * Z₁ ω + Real.sqrt (1 - ρ ^ 2) * Z₂ ω) =
        (inner ℝ v (X ω) / σ' + (ρ * Z₁ ω + Real.sqrt (1 - ρ ^ 2) * Z₂ ω)) * σ' := by
      field_simp
    have hhV : h (V ω) = (inner ℝ v (X ω) / σ' + ρ * Z₁ ω) / Real.sqrt (1 - ρ ^ 2) := by
      dsimp only [h, V]
      have hsub : inner ℝ w (X ω) + σ * Z₁ ω - inner ℝ w (X ω) = σ * Z₁ ω := by ring
      rw [hsub, mul_div_assoc, mul_div_cancel_left₀ _ hσ.ne']
    constructor
    · rintro ⟨hpos, hVB⟩
      refine ⟨hVB, ?_⟩
      rw [hhV, lt_div_iff₀ hsqrt]
      rw [h_alg, mul_pos_iff_of_pos_right hσ'] at hpos
      linarith
    · rintro ⟨hVB, hneg⟩
      refine ⟨?_, hVB⟩
      rw [hhV, lt_div_iff₀ hsqrt] at hneg
      rw [h_alg]
      exact mul_pos (by linarith) hσ'
  have hm_set : MeasurableSet {q : (Rd d × ℝ) × ℝ | q.1 ∈ B ∧ -q.2 < h q.1} := by
    have h1 : MeasurableSet {q : (Rd d × ℝ) × ℝ | q.1 ∈ B} := hB.preimage measurable_fst
    have h2 : MeasurableSet {q : (Rd d × ℝ) × ℝ | -q.2 < h q.1} :=
      measurableSet_lt measurable_snd.neg (hh_meas.comp measurable_fst)
    exact h1.inter h2
  have : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV_meas.aemeasurable
  have : IsProbabilityMeasure (P.map Z₂) := Measure.isProbabilityMeasure_map hM.measurable_Z₂.aemeasurable
  rw [hE_eq, ← Measure.map_apply (hV_meas.prodMk hM.measurable_Z₂) hm_set, h_jointVZ,
      Measure.prod_apply hm_set]
  rw [← lintegral_indicator hB]
  apply lintegral_congr; intro p
  by_cases hpB : p ∈ B
  · rw [Set.indicator_of_mem hpB]
    have hset : Prod.mk p ⁻¹' {q : (Rd d × ℝ) × ℝ | q.1 ∈ B ∧ -q.2 < h q.1} =
        {z₂ : ℝ | -z₂ < h p} := by
      ext z₂; simp [hpB]
    rw [hset, hM.law_Z₂, hgauss_neg (h p)]
    rfl
  · rw [Set.indicator_of_notMem hpB]
    have hset : Prod.mk p ⁻¹' {q : (Rd d × ℝ) × ℝ | q.1 ∈ B ∧ -q.2 < h q.1} = ∅ := by
      ext z₂; simp [hpB]
    rw [hset, measure_empty]
