-- Prove2me | solution 1 for ZOGlobalLB.lemma_E_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:00:35.072108+00:00
-- url     : https://prove2.me/submissions/214e8122-47ce-45cf-90bb-20eae28f0d50

import Mathlib
import Definitions.hex_43.hex_a3.Def_ZOGlobalLB_Admissible
import Definitions.hex_db.hex_f1.Def_ZOGlobalLB_ZOAlg

open MeasureTheory
open scoped ENNReal
open ZOGlobalLB

/-- Abstract Markov step: if the expected cost is `< N₀/3` and success has probability `≥ 2/3`,
then fast success has probability `≥ 1/3`. -/
lemma aux_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N₀ : ℕ)
    (c : Ω → ℕ∞) (hc : Measurable c) (S : Set Ω)
    (h1 : ∫⁻ ω, (c ω : ℝ≥0∞) ∂μ < (N₀ : ℝ≥0∞) / 3)
    (h2 : (2 / 3 : ℝ≥0∞) ≤ μ S) :
    (1 / 3 : ℝ≥0∞) ≤ μ {ω | ω ∈ S ∧ c ω ≤ N₀} := by
  have hms : MeasurableSet {ω | (N₀ : ℕ∞) < c ω} :=
    measurableSet_preimage hc (MeasurableSet.of_discrete (s := Set.Ioi (N₀ : ℕ∞)))
  have hmk : (N₀ : ℝ≥0∞) * μ {ω | (N₀ : ℕ∞) < c ω} ≤ ∫⁻ ω, (c ω : ℝ≥0∞) ∂μ := by
    calc (N₀ : ℝ≥0∞) * μ {ω | (N₀ : ℕ∞) < c ω}
        = ∫⁻ ω in {ω | (N₀ : ℕ∞) < c ω}, (N₀ : ℝ≥0∞) ∂μ := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in {ω | (N₀ : ℕ∞) < c ω}, (c ω : ℝ≥0∞) ∂μ := by
          apply setLIntegral_mono' hms
          intro ω hω
          have : ((N₀ : ℕ∞) : ℝ≥0∞) ≤ (c ω : ℝ≥0∞) :=
            ENat.toENNReal_le.mpr (le_of_lt hω)
          rwa [ENat.toENNReal_coe] at this
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h3 : (N₀ : ℝ≥0∞) * μ {ω | (N₀ : ℕ∞) < c ω} < (N₀ : ℝ≥0∞) * (1 / 3) := by
    rw [mul_one_div]
    exact lt_of_le_of_lt hmk h1
  have h4 : μ {ω | (N₀ : ℕ∞) < c ω} < 1 / 3 := lt_of_mul_lt_mul_left' h3
  by_contra hlt
  push Not at hlt
  have hsub : S ⊆ {ω | ω ∈ S ∧ c ω ≤ N₀} ∪ {ω | (N₀ : ℕ∞) < c ω} := by
    intro ω hω
    by_cases hc' : c ω ≤ N₀
    · left; exact ⟨hω, hc'⟩
    · right; exact not_le.mp hc'
  have h5 := (measure_mono (μ := μ) hsub).trans (measure_union_le _ _)
  have h6 := ENNReal.add_lt_add hlt h4
  have h7 : (1 / 3 : ℝ≥0∞) + 1 / 3 = 2 / 3 := by
    rw [ENNReal.div_add_div_same]; norm_num
  rw [h7] at h6
  exact absurd (h2.trans h5) (not_le.mpr h6)

lemma aux_num : (11 / 48 : ℝ≥0∞) < (1 / 3 : ℝ≥0∞) * (3 / 4) := by
  have e1 : (11 / 48 : ℝ≥0∞) = ENNReal.ofReal (11 / 48) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have e2 : (1 / 3 : ℝ≥0∞) * (3 / 4) = ENNReal.ofReal (1 / 4) := by
    rw [show (1/4 : ℝ) = (1/3) * (3/4) by norm_num, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [e1, e2]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- Abstract averaging step. -/
lemma aux_avg {Ω' Ω : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω] (P : Measure Ω')
    (μ : Measure Ω) [SFinite μ] (N₀ : ℕ) (Eadm : Set Ω') (hEadm : MeasurableSet Eadm)
    (hP : (3 / 4 : ℝ≥0∞) ≤ P Eadm)
    (S : Set (Ω' × Ω)) (hS : MeasurableSet S) (c : Ω' × Ω → ℕ∞) (hc : Measurable c)
    (hfast : (P.prod μ) {p | p ∈ S ∧ c p ≤ N₀} ≤ 11 / 48)
    (hsucc : ∀ ω' ∈ Eadm, (2 / 3 : ℝ≥0∞) ≤ μ {ω | (ω', ω) ∈ S}) :
    ∃ ω' ∈ Eadm, (N₀ : ℝ≥0∞) / 3 ≤ ∫⁻ ω, (c (ω', ω) : ℝ≥0∞) ∂μ := by
  by_contra hcon
  push Not at hcon
  have hcm : MeasurableSet {p : Ω' × Ω | c p ≤ N₀} :=
    measurableSet_preimage hc (MeasurableSet.of_discrete (s := Set.Iic (N₀ : ℕ∞)))
  have hT : MeasurableSet {p : Ω' × Ω | p ∈ S ∧ c p ≤ N₀} := hS.inter hcm
  have key : ∀ ω' ∈ Eadm, (1 / 3 : ℝ≥0∞) ≤
      μ (Prod.mk ω' ⁻¹' {p : Ω' × Ω | p ∈ S ∧ c p ≤ N₀}) := by
    intro ω' hω'
    exact aux_markov μ N₀ (fun ω => c (ω', ω)) (hc.comp measurable_prodMk_left)
      {ω | (ω', ω) ∈ S} (hcon ω' hω') (hsucc ω' hω')
  have hprod : (1 / 3 : ℝ≥0∞) * (3 / 4) ≤ (P.prod μ) {p : Ω' × Ω | p ∈ S ∧ c p ≤ N₀} := by
    rw [Measure.prod_apply hT]
    calc (1 / 3 : ℝ≥0∞) * (3 / 4) ≤ (1 / 3 : ℝ≥0∞) * P Eadm := by gcongr
      _ = ∫⁻ ω' in Eadm, (1 / 3 : ℝ≥0∞) ∂P := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω' in Eadm, μ (Prod.mk ω' ⁻¹' {p : Ω' × Ω | p ∈ S ∧ c p ≤ N₀}) ∂P :=
        setLIntegral_mono' hEadm key
      _ ≤ _ := setLIntegral_le_lintegral _ _
  exact absurd (hprod.trans hfast) (not_le.mpr aux_num)

theorem solution {d n : ℕ} {Δ H L₀ ε : ℝ} (N₀ : ℕ)
    {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (Fam : Ω' → Fin n → E d → ℝ) (Eadm : Set Ω') (hEadm : MeasurableSet Eadm)
    (hadm : ∀ ω' ∈ Eadm, Admissible Δ H L₀ (Fam ω')) (hP : (3 / 4 : ℝ≥0∞) ≤ P Eadm)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ZOAlg d n Ω)
    (hSucc_meas : MeasurableSet {p : Ω' × Ω | A.Succeeds ε (Fam p.1) p.2})
    (hcost_meas : Measurable (fun p : Ω' × Ω => A.cost (Fam p.1) p.2))
    (hfast : (P.prod μ) {p : Ω' × Ω | A.Succeeds ε (Fam p.1) p.2 ∧
        A.cost (Fam p.1) p.2 ≤ N₀} ≤ 11 / 48)
    (hsucc : ∀ F : Fin n → E d → ℝ, Admissible Δ H L₀ F →
        (2 / 3 : ℝ≥0∞) ≤ μ {ω | A.Succeeds ε F ω}) :
    ∃ F : Fin n → E d → ℝ, Admissible Δ H L₀ F ∧
      (N₀ : ℝ≥0∞) / 3 ≤ ∫⁻ ω, (A.cost F ω : ℝ≥0∞) ∂μ := by
  obtain ⟨ω', hω', h⟩ := aux_avg P μ N₀ Eadm hEadm hP _ hSucc_meas _ hcost_meas hfast
    (fun ω' hω' => hsucc _ (hadm ω' hω'))
  exact ⟨Fam ω', hadm ω' hω', h⟩
