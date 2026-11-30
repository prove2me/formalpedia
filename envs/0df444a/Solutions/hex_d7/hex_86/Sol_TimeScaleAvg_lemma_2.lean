-- Prove2me | solution 1 for TimeScaleAvg.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:30:54.24808+00:00
-- url     : https://prove2.me/submissions/a04a9416-4df5-49c6-a6d7-fefdfd3320d9

import Mathlib

open Filter Topology MeasureTheory

theorem solution {δ T c : ℝ} (hδ : 0 ≤ δ) (hT : δ ≤ T) {g h : ℝ → ℝ}
    (hg_nonneg : ∀ t ∈ Set.Icc δ T, 0 ≤ g t) (hg : IntegrableOn g (Set.Icc δ T)) (hc : 0 ≤ c)
    (hh : ContinuousOn h (Set.Icc δ T))
    (hineq : ∀ t ∈ Set.Icc δ T,
      (1 / 2) * h t ^ 2 ≤ (1 / 2) * c ^ 2 + ∫ u in δ..t, h u * g u) :
    ∀ t ∈ Set.Icc δ T, |h t| ≤ c + ∫ u in δ..t, g u := by
  have _ := hδ
  have _ := hT
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hhg : IntegrableOn (fun u => h u * g u) (Set.Icc δ T) :=
    hg.bdd_mul (hh.aestronglyMeasurable measurableSet_Icc) (ae_restrict_of_forall_mem measurableSet_Icc hM)
  have hahg : IntegrableOn (fun u => |h u| * g u) (Set.Icc δ T) :=
    hg.bdd_mul ((continuous_abs.comp_continuousOn hh).aestronglyMeasurable measurableSet_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc fun u hu => by simpa [Real.norm_eq_abs] using hM u hu)
  have hg_ii : ∀ a b, δ ≤ a → a ≤ b → b ≤ T → IntervalIntegrable g volume a b := fun a b ha hab hb =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hg.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)))
  have hhg_ii : ∀ a b, δ ≤ a → a ≤ b → b ≤ T → IntervalIntegrable (fun u => h u * g u) volume a b :=
    fun a b ha hab hb =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hhg.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)))
  have hahg_ii : ∀ a b, δ ≤ a → a ≤ b → b ≤ T → IntervalIntegrable (fun u => |h u| * g u) volume a b :=
    fun a b ha hab hb =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hahg.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)))
  intro t ht
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let Φ : ℝ → ℝ := fun s => (1 / 2) * (c + ε) ^ 2 + ∫ u in δ..s, |h u| * g u
  have hΦ_int_nonneg : ∀ s ∈ Set.Icc δ T, 0 ≤ ∫ u in δ..s, |h u| * g u := fun s hs =>
    intervalIntegral.integral_nonneg hs.1 fun u hu =>
      mul_nonneg (abs_nonneg _) (hg_nonneg u ⟨hu.1, hu.2.trans hs.2⟩)
  have hΦ_lb : ∀ s ∈ Set.Icc δ T, c + ε ≤ Real.sqrt (2 * Φ s) := by
    intro s hs
    have h2Φ : (c + ε) ^ 2 ≤ 2 * Φ s := by
      dsimp [Φ]
      linarith [hΦ_int_nonneg s hs]
    have hsq : Real.sqrt ((c + ε) ^ 2) ≤ Real.sqrt (2 * Φ s) := Real.sqrt_le_sqrt h2Φ
    rwa [Real.sqrt_sq (by linarith)] at hsq
  have hh_le_Φ : ∀ s ∈ Set.Icc δ T, |h s| ≤ Real.sqrt (2 * Φ s) := by
    intro s hs
    have hint_le : ∫ u in δ..s, h u * g u ≤ ∫ u in δ..s, |h u| * g u := by
      refine intervalIntegral.integral_mono_on hs.1 (hhg_ii δ s le_rfl hs.1 hs.2)
        (hahg_ii δ s le_rfl hs.1 hs.2) fun u hu => ?_
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (hg_nonneg u ⟨hu.1, hu.2.trans hs.2⟩)
    have hsq : h s ^ 2 ≤ 2 * Φ s := by
      have h1 := hineq s hs
      have hc2 : c ^ 2 ≤ (c + ε) ^ 2 := by nlinarith
      dsimp [Φ]
      linarith
    have hsqrt : Real.sqrt (h s ^ 2) ≤ Real.sqrt (2 * Φ s) := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs] at hsqrt
  have hΦ_diff : ∀ a b, δ ≤ a → a ≤ b → b ≤ T →
      Φ b - Φ a = ∫ u in a..b, |h u| * g u := by
    intro a b ha hab hb
    dsimp [Φ]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hahg_ii δ a le_rfl ha (hab.trans hb)) (hahg_ii a b ha hab hb)
    linarith
  have hΦ_mono : ∀ a b, δ ≤ a → a ≤ b → b ≤ T →
      Real.sqrt (2 * Φ a) ≤ Real.sqrt (2 * Φ b) := by
    intro a b ha hab hb
    have hnonneg : 0 ≤ ∫ u in a..b, |h u| * g u :=
      intervalIntegral.integral_nonneg hab fun u hu =>
        mul_nonneg (abs_nonneg _) (hg_nonneg u ⟨ha.trans hu.1, hu.2.trans hb⟩)
    have hle : 2 * Φ a ≤ 2 * Φ b := by linarith [hΦ_diff a b ha hab hb]
    exact Real.sqrt_le_sqrt hle
  suffices hgoal : Real.sqrt (2 * Φ t) ≤ (c + ε) + ∫ u in δ..t, g u by
    have h1 := (hh_le_Φ t ht).trans hgoal
    linarith
  let G : ℝ := ∫ u in δ..t, g u
  have hG_nonneg : 0 ≤ G :=
    intervalIntegral.integral_nonneg ht.1 fun u hu => hg_nonneg u ⟨hu.1, hu.2.trans ht.2⟩
  refine le_of_forall_pos_le_add fun δ₁ hδ₁ => ?_
  rcases eq_or_lt_of_le ht.1 with rfl | hδt
  · have hΦδ : Φ δ = (1 / 2) * (c + ε) ^ 2 := by simp [Φ]
    have hG0 : ∫ u in δ..δ, g u = 0 := by simp
    rw [hΦδ, show 2 * ((1 / 2) * (c + ε) ^ 2) = (c + ε) ^ 2 by ring,
      Real.sqrt_sq (by linarith), hG0]
    linarith
  · let η : ℝ := δ₁ * (c + ε) / (G + 1)
    have hη : 0 < η := by positivity
    obtain ⟨r, hr, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hh) η hη
    obtain ⟨N, hN_gt⟩ := exists_nat_gt ((t - δ) / r)
    have hN_pos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      subst hN0
      have : 0 < (t - δ) / r := div_pos (sub_pos.mpr hδt) hr
      norm_num at hN_gt
      linarith
    have hstep_lt : (t - δ) / (N : ℝ) < r := by
      have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      exact (div_lt_iff₀ hN_pos_r).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hr).mp hN_gt)
    let τ : ℕ → ℝ := fun k => δ + (k : ℝ) * (t - δ) / (N : ℝ)
    have hτ0 : τ 0 = δ := by simp [τ]
    have hτN : τ N = t := by
      dsimp [τ]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      field_simp [hN0]
      ring
    have hτ_le : ∀ k ≤ N, δ ≤ τ k ∧ τ k ≤ t := by
      intro k hk
      have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hk_r : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      refine ⟨?_, ?_⟩
      · dsimp [τ]
        have : 0 ≤ (k : ℝ) * (t - δ) / (N : ℝ) := by positivity
        linarith
      · dsimp [τ]
        have h1 : (k : ℝ) * (t - δ) / (N : ℝ) ≤ t - δ := by
          rw [div_le_iff₀ hN0]
          nlinarith
        linarith
    have hτ_step_le : ∀ k, τ k ≤ τ (k + 1) := by
      intro k
      dsimp [τ]
      have h1 : (k : ℝ) * (t - δ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (t - δ) / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        push_cast
        nlinarith
      linarith
    have hstep_bound : ∀ k < N,
        Real.sqrt (2 * Φ (τ (k + 1))) - Real.sqrt (2 * Φ (τ k)) ≤
          (1 + η / (c + ε)) * ∫ u in τ k..τ (k + 1), g u := by
      intro k hk
      have hτk_mem : τ k ∈ Set.Icc δ T := ⟨(hτ_le k hk.le).1, (hτ_le k hk.le).2.trans ht.2⟩
      have hτk1_mem : τ (k + 1) ∈ Set.Icc δ T := ⟨(hτ_le (k + 1) hk).1, (hτ_le (k + 1) hk).2.trans ht.2⟩
      have hstep : τ k ≤ τ (k + 1) := hτ_step_le k
      have hg_sub_nonneg : 0 ≤ ∫ u in τ k..τ (k + 1), g u :=
        intervalIntegral.integral_nonneg hstep fun u hu =>
          hg_nonneg u ⟨hτk_mem.1.trans hu.1, hu.2.trans hτk1_mem.2⟩
      have hΦ_step : Φ (τ (k + 1)) - Φ (τ k) ≤
          (Real.sqrt (2 * Φ (τ k)) + η) * ∫ u in τ k..τ (k + 1), g u := by
        rw [hΦ_diff (τ k) (τ (k + 1)) hτk_mem.1 hstep hτk1_mem.2, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hstep (hahg_ii (τ k) (τ (k + 1)) hτk_mem.1 hstep hτk1_mem.2)
          ((hg_ii (τ k) (τ (k + 1)) hτk_mem.1 hstep hτk1_mem.2).const_mul _) fun u hu => ?_
        have hu_mem : u ∈ Set.Icc δ T := ⟨hτk_mem.1.trans hu.1, hu.2.trans hτk1_mem.2⟩
        have hdist_u : dist u (τ k) < r := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
          have hdiff : τ (k + 1) - τ k = (t - δ) / (N : ℝ) := by
            dsimp [τ]
            push_cast
            ring
          linarith [hu.2]
        have hdist_h : dist (h u) (h (τ k)) < η := huc u hu_mem (τ k) hτk_mem hdist_u
        rw [Real.dist_eq] at hdist_h
        have habs_u : |h u| ≤ Real.sqrt (2 * Φ (τ k)) + η := by
          have h1 : |h u| ≤ |h (τ k)| + |h u - h (τ k)| := by
            have := abs_add_le (h (τ k)) (h u - h (τ k))
            simpa [add_sub_cancel] using this
          linarith [hh_le_Φ (τ k) hτk_mem]
        exact mul_le_mul_of_nonneg_right habs_u (hg_nonneg u hu_mem)
      let A : ℝ := Real.sqrt (2 * Φ (τ k))
      let B : ℝ := Real.sqrt (2 * Φ (τ (k + 1)))
      have hA_lb : c + ε ≤ A := hΦ_lb (τ k) hτk_mem
      have hA_pos : 0 < A := lt_of_lt_of_le (by linarith) hA_lb
      have hAB : A ≤ B := hΦ_mono (τ k) (τ (k + 1)) hτk_mem.1 hstep hτk1_mem.2
      have hsq_diff : B ^ 2 - A ^ 2 = 2 * (Φ (τ (k + 1)) - Φ (τ k)) := by
        have h2a : 0 ≤ 2 * Φ (τ k) := by
          have hnn := hΦ_int_nonneg (τ k) hτk_mem
          dsimp [Φ]; linarith [sq_nonneg (c + ε)]
        have h2b : 0 ≤ 2 * Φ (τ (k + 1)) := by
          have hnn := hΦ_int_nonneg (τ (k + 1)) hτk1_mem
          dsimp [Φ]; linarith [sq_nonneg (c + ε)]
        dsimp [A, B]
        rw [Real.sq_sqrt h2a, Real.sq_sqrt h2b]
        ring
      have hmul_le : (B - A) * (2 * A) ≤ 2 * (A + η) * ∫ u in τ k..τ (k + 1), g u := by
        calc (B - A) * (2 * A)
            ≤ (B - A) * (B + A) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hAB)
          _ = B ^ 2 - A ^ 2 := by ring
          _ = 2 * (Φ (τ (k + 1)) - Φ (τ k)) := hsq_diff
          _ ≤ 2 * ((A + η) * ∫ u in τ k..τ (k + 1), g u) := by linarith
          _ = 2 * (A + η) * ∫ u in τ k..τ (k + 1), g u := by ring
      have hdiv : B - A ≤ (1 + η / A) * ∫ u in τ k..τ (k + 1), g u := by
        have h2A : 0 < 2 * A := by positivity
        have h1 : B - A ≤ (2 * (A + η) * ∫ u in τ k..τ (k + 1), g u) / (2 * A) :=
          (le_div_iff₀ h2A).mpr hmul_le
        have h2 : (2 * (A + η) * ∫ u in τ k..τ (k + 1), g u) / (2 * A) =
            (1 + η / A) * ∫ u in τ k..τ (k + 1), g u := by
          field_simp [hA_pos.ne']
        rwa [h2] at h1
      have hη_div : η / A ≤ η / (c + ε) :=
        div_le_div_of_nonneg_left hη.le (by linarith) hA_lb
      exact hdiv.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hη_div) hg_sub_nonneg)
    have hsum_step : ∑ k ∈ Finset.range N, (Real.sqrt (2 * Φ (τ (k + 1))) - Real.sqrt (2 * Φ (τ k))) ≤
        ∑ k ∈ Finset.range N, (1 + η / (c + ε)) * ∫ u in τ k..τ (k + 1), g u :=
      Finset.sum_le_sum fun k hk => hstep_bound k (Finset.mem_range.mp hk)
    have hLHS : ∑ k ∈ Finset.range N, (Real.sqrt (2 * Φ (τ (k + 1))) - Real.sqrt (2 * Φ (τ k))) =
        Real.sqrt (2 * Φ t) - (c + ε) := by
      rw [Finset.sum_range_sub (fun k => Real.sqrt (2 * Φ (τ k))), hτ0, hτN]
      have hΦδ : Φ δ = (1 / 2) * (c + ε) ^ 2 := by simp [Φ]
      rw [hΦδ, show 2 * ((1 / 2) * (c + ε) ^ 2) = (c + ε) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    have hRHS : ∑ k ∈ Finset.range N, (1 + η / (c + ε)) * ∫ u in τ k..τ (k + 1), g u =
        (1 + η / (c + ε)) * G := by
      rw [← Finset.mul_sum]
      congr 1
      have hsum_int := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := g)
        (a := τ) (n := N) fun k hk =>
          hg_ii (τ k) (τ (k + 1)) (hτ_le k hk.le).1 (hτ_step_le k) ((hτ_le (k + 1) hk).2.trans ht.2)
      rwa [hτ0, hτN] at hsum_int
    rw [hLHS, hRHS] at hsum_step
    have hηG : (η / (c + ε)) * G ≤ δ₁ := by
      have hce : c + ε ≠ 0 := by linarith
      have hG1 : (0 : ℝ) < G + 1 := by linarith
      calc (η / (c + ε)) * G
          = δ₁ * (G / (G + 1)) := by
            dsimp [η]
            field_simp [hce]
        _ ≤ δ₁ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hδ₁.le
            exact (div_le_one hG1).mpr (by linarith)
        _ = δ₁ := mul_one _
    linarith
