-- Prove2me | solution 1 for FoundationsML.ModelSelection.countable_family_two_sided_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:07:31.221672+00:00
-- url     : https://prove2.me/submissions/a04442b6-ae53-4f92-9117-3bfec951caa0

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_7d.hex_1e.Thm_FoundationsML_ModelSelection_single_hypothesis_two_sided
import Theorems.hex_73.hex_e0.Thm_FoundationsML_ModelSelection_weighted_union_bound_inverse_square
import Theorems.hex_1a.hex_93.Thm_FoundationsML_ModelSelection_prob_ge_one_sub_of_compl_le

open MeasureTheory

namespace FoundationsML.ModelSelection.CFAux

lemma compl_le_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) {d : ℝ} (h : 1 - d ≤ (μ s).toReal) :
    μ sᶜ ≤ ENNReal.ofReal d := by
  rw [prob_compl_eq_one_sub hs]
  rw [← ENNReal.ofReal_toReal (a := 1 - μ s) (by simp)]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]; linarith

end FoundationsML.ModelSelection.CFAux

open FoundationsML.ModelSelection FoundationsML.ModelSelection.CFAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (g : ℕ → (X → ℝ)) (hg : ∀ k, ∀ x, g k x = 1 ∨ g k x = -1) (hg_meas : ∀ k, Measurable (g k))
    (n : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    MeasurableSet {S : Fin n → X | ∀ k : ℕ, 1 ≤ k →
        |EmpiricalError S c (g k) - GeneralizationError D c (g k)| ≤
          Real.sqrt (Real.log k / n) + Real.sqrt (Real.log (4 / δ) / (2 * n))} ∧
    (1 - δ) ≤ (Measure.pi (fun _ : Fin n => D) {S : Fin n → X | ∀ k : ℕ, 1 ≤ k →
        |EmpiricalError S c (g k) - GeneralizationError D c (g k)| ≤
          Real.sqrt (Real.log k / n) + Real.sqrt (Real.log (4 / δ) / (2 * n))}).toReal := by
  set μ := Measure.pi (fun _ : Fin n => D) with hμ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL4 : Real.log 4 < Real.log (4 / δ) := by
    apply Real.log_lt_log (by norm_num)
    rw [lt_div_iff₀ hδ]; nlinarith
  have hL2 : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℕ → ℝ := fun k => Real.sqrt (Real.log k / n) + Real.sqrt (Real.log (4 / δ) / (2 * n))
    with ht
  set E : ℕ → Set (Fin n → X) := fun k => {S : Fin n → X |
      |EmpiricalError S c (g k) - GeneralizationError D c (g k)| ≤ t k} with hE
  have hEk : ∀ k : ℕ, 1 ≤ k → MeasurableSet (E k) ∧
      μ (E k)ᶜ ≤ ENNReal.ofReal ((δ / 2) / (k : ℝ) ^ 2) := by
    intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlogk : 0 ≤ Real.log k := Real.log_nonneg hk'
    have hq1 : 0 ≤ Real.log k / n := div_nonneg hlogk hn'.le
    have hq2 : 0 ≤ Real.log (4 / δ) / (2 * n) := div_nonneg (by linarith) (by positivity)
    have s1 := Real.sq_sqrt hq1
    have s2 := Real.sq_sqrt hq2
    have r1 := Real.sqrt_nonneg (Real.log k / n)
    have r2 := Real.sqrt_nonneg (Real.log (4 / δ) / (2 * n))
    have htk0 : 0 ≤ t k := by simp only [ht]; positivity
    -- 2 n t^2 ≥ 2 log k + log(4/δ)
    have hsq : 2 * Real.log k + Real.log (4 / δ) ≤ 2 * n * t k ^ 2 := by
      have e1 : (n : ℝ) * (Real.log k / n) = Real.log k := by field_simp
      have e2 : (n : ℝ) * (Real.log (4 / δ) / (2 * n)) = Real.log (4 / δ) / 2 := by field_simp
      have : 0 ≤ (n : ℝ) * (Real.sqrt (Real.log k / n) *
          Real.sqrt (Real.log (4 / δ) / (2 * n))) := by positivity
      simp only [ht]; nlinarith
    set d := 2 * Real.exp (-(2 * n * t k ^ 2)) with hd
    have hd0 : 0 < d := by positivity
    have hd_le : d ≤ (δ / 2) / (k : ℝ) ^ 2 := by
      have hk0 : (0 : ℝ) < k := by linarith
      have : Real.exp (-(2 * n * t k ^ 2)) ≤ Real.exp (-(2 * Real.log k + Real.log (4 / δ))) :=
        Real.exp_le_exp.2 (by linarith)
      have e : Real.exp (-(2 * Real.log k + Real.log (4 / δ))) = δ / 4 / (k : ℝ) ^ 2 := by
        rw [Real.exp_neg, Real.exp_add, Real.exp_log (by positivity),
          show 2 * Real.log k = Real.log ((k : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
          Real.exp_log (by positivity)]
        field_simp
      rw [hd]; rw [e] at this
      have : 2 * Real.exp (-(2 * n * t k ^ 2)) ≤ 2 * (δ / 4 / (k : ℝ) ^ 2) := by linarith
      calc 2 * Real.exp (-(2 * n * t k ^ 2)) ≤ 2 * (δ / 4 / (k : ℝ) ^ 2) := this
        _ = δ / 2 / (k : ℝ) ^ 2 := by ring
    have hd1 : d < 1 := by
      have hpos : Real.log 2 < 2 * n * t k ^ 2 := by nlinarith
      rw [hd]
      have : Real.exp (-(2 * n * t k ^ 2)) < Real.exp (-Real.log 2) := Real.exp_lt_exp.2 (by linarith)
      have e2 : Real.exp (-Real.log 2) = 1 / 2 := by
        rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      linarith
    have hTS := FoundationsML.ModelSelection.single_hypothesis_two_sided D c hc hc_meas (g k) (hg k)
      (hg_meas k) n hn d hd0 hd1
    have hthr : Real.sqrt (Real.log (2 / d) / (2 * n)) = t k := by
      have : 2 / d = Real.exp (2 * n * t k ^ 2) := by
        rw [hd, Real.exp_neg]; field_simp
      rw [this, Real.log_exp, show 2 * (n : ℝ) * t k ^ 2 / (2 * n) = t k ^ 2 by field_simp]
      exact Real.sqrt_sq htk0
    rw [hthr] at hTS
    exact ⟨hTS.1, (compl_le_of_prob μ hTS.1 hTS.2).trans (ENNReal.ofReal_le_ofReal hd_le)⟩
  have hset : {S : Fin n → X | ∀ k : ℕ, 1 ≤ k →
      |EmpiricalError S c (g k) - GeneralizationError D c (g k)| ≤
        Real.sqrt (Real.log k / n) + Real.sqrt (Real.log (4 / δ) / (2 * n))} =
      ⋂ k : ℕ, E (k + 1) := by
    ext S
    simp only [Set.mem_setOf_eq, Set.mem_iInter, hE, ht]
    constructor
    · intro H k; exact_mod_cast H (k + 1) (by omega)
    · intro H k hk
      have := H (k - 1)
      rwa [Nat.sub_add_cancel hk] at this
  rw [hset]
  have hmeas : MeasurableSet (⋂ k : ℕ, E (k + 1)) :=
    MeasurableSet.iInter (fun k => (hEk (k + 1) (by omega)).1)
  refine ⟨hmeas, ?_⟩
  have hU := FoundationsML.ModelSelection.weighted_union_bound_inverse_square μ E (δ / 2)
    (by linarith) (fun k hk => (hEk k hk).2)
  rw [show 2 * (δ / 2) = δ by ring] at hU
  exact FoundationsML.ModelSelection.prob_ge_one_sub_of_compl_le μ _ δ hδ.le hU
