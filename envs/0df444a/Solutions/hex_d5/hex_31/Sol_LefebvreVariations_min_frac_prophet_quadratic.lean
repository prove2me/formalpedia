-- Prove2me | solution 1 for LefebvreVariations.min_frac_prophet_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:14:27.219466+00:00
-- url     : https://prove2.me/submissions/b9c64d4d-04c0-439f-8c29-96979c8fc23e

import Mathlib

set_option autoImplicit false

open MeasureTheory

namespace ProphW

lemma ae_Icc {ν : Measure ℝ} {ℓ u : ℝ} (h : ν (Set.Icc ℓ u)ᶜ = 0) : ∀ᵐ c ∂ν, c ∈ Set.Icc ℓ u := by
  rw [ae_iff]; exact h

lemma int_id {ν : Measure ℝ} [IsProbabilityMeasure ν] {ℓ u : ℝ} (h : ν (Set.Icc ℓ u)ᶜ = 0) :
    Integrable (fun c : ℝ => c) ν :=
  Integrable.of_mem_Icc ℓ u measurable_id.aemeasurable (ae_Icc h)

lemma int_sq {ν : Measure ℝ} [IsProbabilityMeasure ν] {ℓ u : ℝ} (hℓ : 0 < ℓ) (h : ν (Set.Icc ℓ u)ᶜ = 0) :
    Integrable (fun c : ℝ => c ^ 2) ν := by
  refine Integrable.of_mem_Icc 0 (u ^ 2) (by fun_prop) ?_
  filter_upwards [ae_Icc h] with c hc
  exact ⟨sq_nonneg _, by nlinarith [hc.1, hc.2]⟩

lemma int_lin {ν : Measure ℝ} [IsProbabilityMeasure ν] {ℓ u : ℝ} (h : ν (Set.Icc ℓ u)ᶜ = 0) (μ : ℝ)
    (hm : ∫ c, c ∂ν = μ) : ∫ c, ((ℓ + u) * c - ℓ * u) ∂ν = (ℓ + u) * μ - ℓ * u := by
  rw [integral_sub ((int_id h).const_mul _) (integrable_const _), integral_const_mul, hm]
  simp

lemma sq_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {ℓ u μ : ℝ} (hℓ : 0 < ℓ)
    (h : ν (Set.Icc ℓ u)ᶜ = 0) (hm : ∫ c, c ∂ν = μ) :
    ∫ c, c ^ 2 ∂ν ≤ (ℓ + u) * μ - ℓ * u := by
  rw [← int_lin h μ hm]
  refine integral_mono_ae (int_sq hℓ h) (((int_id h).const_mul _).sub (integrable_const _)) ?_
  filter_upwards [ae_Icc h] with c hc
  nlinarith [hc.1, hc.2]

lemma two_int (A B : ENNReal) (hA : A ≠ ⊤) (hB : B ≠ ⊤) (ℓ u : ℝ) (φ : ℝ → ℝ) :
    ∫ c, φ c ∂(A • Measure.dirac ℓ + B • Measure.dirac u) = A.toReal * φ ℓ + B.toReal * φ u := by
  have i1 : Integrable φ (Measure.dirac ℓ) := integrable_dirac (by simp)
  have i2 : Integrable φ (Measure.dirac u) := integrable_dirac (by simp)
  rw [integral_add_measure (i1.smul_measure hA) (i2.smul_measure hB), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

lemma two_apply (A B : ENNReal) (ℓ u : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    (A • Measure.dirac ℓ + B • Measure.dirac u) s = A * s.indicator 1 ℓ + B * s.indicator 1 u := by
  simp [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs]

end ProphW

open ProphW in
theorem solution (ℓ μ u : ℝ) (hℓ : 0 < ℓ) (hℓμ : ℓ ≤ μ) (hμu : μ ≤ u) :
    let f : ℝ → ℝ := fun c => -(c ^ 2)
    let 𝒞 : Set (Measure ℝ) :=
      {ν | IsProbabilityMeasure ν ∧ ν (Set.Icc ℓ u)ᶜ = 0 ∧ ∫ c, c ∂ν = μ}
    let Dstar : Measure ℝ :=
      ENNReal.ofReal ((u - μ) / (u - ℓ)) • Measure.dirac ℓ +
        ENNReal.ofReal ((μ - ℓ) / (u - ℓ)) • Measure.dirac u
    (∀ νstar ∈ 𝒞, (∀ ν ∈ 𝒞, ∫ c, f c ∂νstar ≤ ∫ c, f c ∂ν) →
        νstar ({ℓ, u} : Set ℝ)ᶜ = 0 ∧ (ℓ < u → νstar = Dstar)) ∧
      (ℓ < u → Dstar ∈ 𝒞 ∧ ∀ ν ∈ 𝒞, ∫ c, f c ∂Dstar ≤ ∫ c, f c ∂ν) := by
  intro f 𝒞 Dstar
  -- facts about Dstar when ℓ < u
  have Dfacts : ℓ < u → Dstar ∈ 𝒞 ∧ ∫ c, c ^ 2 ∂Dstar = (ℓ + u) * μ - ℓ * u := by
    intro hlu
    have hd : 0 < u - ℓ := by linarith
    set a := (u - μ) / (u - ℓ) with ha
    set b := (μ - ℓ) / (u - ℓ) with hb
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hd.le
    have hb0 : 0 ≤ b := div_nonneg (by linarith) hd.le
    have hab : a + b = 1 := by rw [ha, hb, ← add_div]; field_simp; ring
    have hint : ∀ φ : ℝ → ℝ, ∫ c, φ c ∂Dstar = a * φ ℓ + b * φ u := by
      intro φ
      rw [two_int _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ha0,
        ENNReal.toReal_ofReal hb0]
    refine ⟨⟨⟨?_⟩, ?_, ?_⟩, ?_⟩
    · rw [two_apply _ _ _ _ _ MeasurableSet.univ]
      simp only [Set.indicator_univ, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_add ha0 hb0, hab, ENNReal.ofReal_one]
    · rw [two_apply _ _ _ _ _ measurableSet_Icc.compl]
      have h1 : ℓ ∉ (Set.Icc ℓ u)ᶜ := by simp [hlu.le]
      have h2 : u ∉ (Set.Icc ℓ u)ᶜ := by simp [hlu.le]
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · rw [hint (fun c => c), ha, hb]; field_simp; ring
    · rw [hint (fun c => c ^ 2), ha, hb]; field_simp; ring
  refine ⟨?_, fun hlu => ⟨(Dfacts hlu).1, ?_⟩⟩
  · rintro νs ⟨hprob, hsupp, hmean⟩ hmin
    haveI := hprob
    have hsupp2 : νs ({ℓ, u} : Set ℝ)ᶜ = 0 := by
      rcases eq_or_lt_of_le (hℓμ.trans hμu) with heq | hlu
      · subst heq
        have : ({ℓ, ℓ} : Set ℝ) = Set.Icc ℓ ℓ := by simp
        rw [this]; exact hsupp
      · obtain ⟨hD, hD2⟩ := Dfacts hlu
        have hm := hmin Dstar hD
        simp only [f, integral_neg] at hm
        rw [hD2] at hm
        have hle := sq_le hℓ hsupp hmean
        -- the slack integral vanishes
        have hg : ∫ c, ((ℓ + u) * c - ℓ * u - c ^ 2) ∂νs = 0 := by
          have hI1 : Integrable (fun c : ℝ => (ℓ + u) * c - ℓ * u) νs :=
            ((int_id hsupp).const_mul _).sub (integrable_const _)
          rw [integral_sub (f := fun c : ℝ => (ℓ + u) * c - ℓ * u) (g := fun c : ℝ => c ^ 2) hI1
            (int_sq hℓ hsupp), int_lin hsupp μ hmean]
          linarith
        have hnn : 0 ≤ᵐ[νs] fun c => (ℓ + u) * c - ℓ * u - c ^ 2 := by
          filter_upwards [ae_Icc hsupp] with c hc
          simp only [Pi.zero_apply]; nlinarith [hc.1, hc.2]
        have hz := (integral_eq_zero_iff_of_nonneg_ae hnn
          ((((int_id hsupp).const_mul _).sub (integrable_const _)).sub (int_sq hℓ hsupp))).mp hg
        have hae : ∀ᵐ c ∂νs, c ∈ ({ℓ, u} : Set ℝ) := by
          filter_upwards [hz] with c hc
          simp only [Pi.zero_apply] at hc
          have : (c - ℓ) * (c - u) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; left; linarith
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; right; linarith
        exact ae_iff.mp hae
    refine ⟨hsupp2, fun hlu => ?_⟩
    -- νs is a combination of the two Dirac masses
    set A := νs {ℓ} with hA
    set B := νs {u} with hB
    have hne : ℓ ≠ u := hlu.ne
    have hdec : νs = A • Measure.dirac ℓ + B • Measure.dirac u := by
      ext s hs
      rw [two_apply _ _ _ _ _ hs, ← measure_inter_conull (s := s) hsupp2]
      have hsplit : s ∩ {ℓ, u} = (s ∩ {ℓ}) ∪ (s ∩ {u}) := by
        rw [Set.insert_eq, Set.inter_union_distrib_left]
      have hdisj : Disjoint (s ∩ {ℓ}) (s ∩ {u}) := by
        rw [Set.disjoint_left]
        intro x hx hx'
        exact hne (hx.2.symm.trans hx'.2)
      rw [hsplit, measure_union hdisj (hs.inter (measurableSet_singleton u))]
      by_cases h1 : ℓ ∈ s <;> by_cases h2 : u ∈ s
      · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h1),
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h2)]
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hA, hB]
      · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h1),
          Set.inter_singleton_eq_empty.mpr h2]
        simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, hA, hB]
      · rw [Set.inter_singleton_eq_empty.mpr h1,
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h2)]
        simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, hA, hB]
      · rw [Set.inter_singleton_eq_empty.mpr h1, Set.inter_singleton_eq_empty.mpr h2]
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, hA, hB]
    have hAt : A ≠ ⊤ := measure_ne_top _ _
    have hBt : B ≠ ⊤ := measure_ne_top _ _
    have hmass : A.toReal + B.toReal = 1 := by
      have h := measure_univ (μ := νs)
      rw [hdec, two_apply _ _ _ _ _ MeasurableSet.univ] at h
      simp only [Set.indicator_univ, Pi.one_apply, mul_one] at h
      rw [← ENNReal.toReal_add hAt hBt, h, ENNReal.toReal_one]
    have hmean2 : A.toReal * ℓ + B.toReal * u = μ := by
      rw [← hmean, hdec, two_int _ _ hAt hBt]
    have hd : 0 < u - ℓ := by linarith
    have eA : A.toReal = (u - μ) / (u - ℓ) := by
      rw [eq_div_iff hd.ne']; nlinarith
    have eB : B.toReal = (μ - ℓ) / (u - ℓ) := by
      rw [eq_div_iff hd.ne']; nlinarith
    rw [hdec]
    show A • Measure.dirac ℓ + B • Measure.dirac u = ENNReal.ofReal ((u - μ) / (u - ℓ)) • Measure.dirac ℓ +
        ENNReal.ofReal ((μ - ℓ) / (u - ℓ)) • Measure.dirac u
    rw [← eA, ← eB, ENNReal.ofReal_toReal hAt, ENNReal.ofReal_toReal hBt]
  · rintro ν ⟨hprob, hsupp, hmean⟩
    haveI := hprob
    simp only [f, integral_neg]
    rw [(Dfacts hlu).2]
    linarith [sq_le hℓ hsupp hmean]
