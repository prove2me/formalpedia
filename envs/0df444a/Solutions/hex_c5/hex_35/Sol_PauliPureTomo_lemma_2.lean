-- Prove2me | solution 1 for PauliPureTomo.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:43:32.770084+00:00
-- url     : https://prove2.me/submissions/6f9c0d60-c468-436d-b097-f3b7829920b6

import Mathlib

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (Y : Fin n → Ω → ℝ) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hbd : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-1 : ℝ) 1) (γ : ℝ) (hγ : 1 ≤ γ) :
    μ {ω | γ * Real.sqrt n < |∑ i, (Y i ω - ∫ ω', Y i ω' ∂μ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-γ ^ 2 / 8)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : {ω | γ * Real.sqrt ((0:ℕ):ℝ) < |∑ i : Fin 0, (Y i ω - ∫ ω', Y i ω' ∂μ)|} = ∅ := by
      ext ω; simp
    rw [this]; simp
  have hint : ∀ i, Integrable (Y i) μ := by
    intro i
    refine Integrable.of_bound (hY i).aestronglyMeasurable 1 ?_
    filter_upwards [hbd i] with ω hω
    rw [Real.norm_eq_abs, abs_le]; exact ⟨hω.1, hω.2⟩
  have hbm : ∀ i, |∫ ω', Y i ω' ∂μ| ≤ 1 := by
    intro i
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := Y i) (C := 1)
      (by filter_upwards [hbd i] with ω hω; rw [Real.norm_eq_abs, abs_le]; exact ⟨hω.1, hω.2⟩)
    simpa using this
  set Z : Fin n → Ω → ℝ := fun i ω => Y i ω - ∫ ω', Y i ω' ∂μ with hZ
  have hZind : iIndepFun Z μ :=
    hind.comp (fun i (x : ℝ) => x - ∫ ω', Y i ω' ∂μ) (fun i => by fun_prop)
  have hZs : ∀ i, HasSubgaussianMGF (Z i) 1 μ := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ) (X := Z i)
      (a := -1 - ∫ ω', Y i ω' ∂μ) (b := 1 - ∫ ω', Y i ω' ∂μ)
      ((hY i).sub measurable_const).aemeasurable
      (by filter_upwards [hbd i] with ω hω; simp only [hZ]; constructor <;> linarith [hω.1, hω.2])
      (by simp only [hZ]; rw [integral_sub (hint i) (integrable_const _)]; simp)
    have e : ((‖(1 - ∫ ω', Y i ω' ∂μ) - (-1 - ∫ ω', Y i ω' ∂μ)‖₊ / 2) ^ 2 : NNReal) = 1 := by
      have : (1 - ∫ ω', Y i ω' ∂μ) - (-1 - ∫ ω', Y i ω' ∂μ) = 2 := by ring
      rw [this]
      apply NNReal.eq
      simp
    rwa [e] at h
  have hsum : ∑ i : Fin n, (1 : NNReal) = n := by simp
  have key : ∀ (W : Fin n → Ω → ℝ), iIndepFun W μ → (∀ i, HasSubgaussianMGF (W i) 1 μ) →
      μ.real {ω | γ * Real.sqrt n ≤ ∑ i, W i ω} ≤ Real.exp (-γ ^ 2 / 8) := by
    intro W hW hWs
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ) (c := fun _ => (1:NNReal)) hW
      (fun i _ => hWs i) (ε := γ * Real.sqrt n) (by positivity)
    refine h.trans ?_
    apply Real.exp_le_exp.mpr
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have : -(γ ^ 2 * (n:ℝ)) / (2 * ((n:ℝ) * 1)) = -γ ^ 2 / 2 := by field_simp
    rw [this]
    have : 0 ≤ γ ^ 2 := by positivity
    linarith
  have h1 := key Z hZind hZs
  have h2 := key (fun i ω => -Z i ω) (hZind.comp (fun i (x:ℝ) => -x) (fun i => by fun_prop))
    (fun i => (hZs i).neg)
  have hsub : {ω | γ * Real.sqrt n < |∑ i, (Y i ω - ∫ ω', Y i ω' ∂μ)|} ⊆
      {ω | γ * Real.sqrt n ≤ ∑ i, Z i ω} ∪ {ω | γ * Real.sqrt n ≤ ∑ i, -Z i ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.sum_neg_distrib]
    rcases lt_abs.mp hω with h | h
    · left; exact h.le
    · right; linarith
  have hfin : ∀ (S : Set Ω), μ S = ENNReal.ofReal (μ.real S) := by
    intro S; simp [Measure.real]
  calc μ _ ≤ μ ({ω | γ * Real.sqrt n ≤ ∑ i, Z i ω} ∪ {ω | γ * Real.sqrt n ≤ ∑ i, -Z i ω}) :=
        measure_mono hsub
    _ ≤ μ {ω | γ * Real.sqrt n ≤ ∑ i, Z i ω} + μ {ω | γ * Real.sqrt n ≤ ∑ i, -Z i ω} :=
        measure_union_le _ _
    _ = ENNReal.ofReal (μ.real {ω | γ * Real.sqrt n ≤ ∑ i, Z i ω}) +
        ENNReal.ofReal (μ.real {ω | γ * Real.sqrt n ≤ ∑ i, -Z i ω}) := by
        rw [← hfin, ← hfin]
    _ ≤ ENNReal.ofReal (Real.exp (-γ ^ 2 / 8)) + ENNReal.ofReal (Real.exp (-γ ^ 2 / 8)) :=
        add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
    _ = ENNReal.ofReal (2 * Real.exp (-γ ^ 2 / 8)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring
