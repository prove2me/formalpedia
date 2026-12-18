-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_1_piecewise_affine_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:41:53.179889+00:00
-- url     : https://prove2.me/submissions/72a50d1b-9f69-4e4e-b0fb-e76f6e2ddcae

import Mathlib

theorem solution (M : ℝ) (hM : 0 < M) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 M)) (hmono : MonotoneOn f (Set.Icc 0 M)) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (n : ℕ) (s : ℕ → ℝ) (g : ℝ → ℝ), 0 < n ∧ s 0 = 0 ∧ s n = M ∧ StrictMono s ∧
      Continuous g ∧ StrictMono g ∧
      (∀ j < n, ∃ a b : ℝ, 0 < a ∧ ∀ x ∈ Set.Icc (s j) (s (j + 1)), g x = a * x + b) ∧
      (∃ a : ℝ, 0 < a ∧ ∀ x, M ≤ x → g x = g M + a * (x - M)) ∧
      ∀ x ∈ Set.Icc 0 M, |f x - g x| ≤ ε := by
  -- uniform continuity on the compact interval
  have huc : UniformContinuousOn f (Set.Icc 0 M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (M / δ)
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (div_pos hM hδ) hn
    exact_mod_cast this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
  set h : ℝ := M / n with hh
  have hpos : 0 < h := div_pos hM hn'
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hn']
    rw [div_lt_iff₀ hδ] at hn
    linarith
  set s : ℕ → ℝ := fun k => k * h with hs
  have hsn : s n = M := by simp only [hs, hh]; field_simp
  have hsmono : StrictMono s := fun a b hab => by
    simp only [hs]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hab) hpos
  have hsmem : ∀ k ≤ n, s k ∈ Set.Icc 0 M := by
    intro k hk
    refine ⟨by simp only [hs]; positivity, ?_⟩
    rw [← hsn]; exact hsmono.monotone hk
  set η : ℝ := ε / (2 * M) with hη
  have hηpos : 0 < η := by positivity
  have hηM : η * M = ε / 2 := by simp only [hη]; field_simp
  set Δ : ℕ → ℝ := fun k => f (s (k + 1)) - f (s k) with hΔ
  have hΔnn : ∀ k < n, 0 ≤ Δ k := by
    intro k hk
    simp only [hΔ, sub_nonneg]
    exact hmono (hsmem k hk.le) (hsmem (k + 1) hk) (hsmono.monotone (Nat.le_succ k))
  have hΔle : ∀ k < n, Δ k ≤ ε / 2 := by
    intro k hk
    have hd : dist (s (k + 1)) (s k) < δ := by
      rw [Real.dist_eq]
      have : s (k + 1) - s k = h := by simp only [hs]; push_cast; ring
      rw [this, abs_of_pos hpos]; exact hhδ
    have := hδf _ (hsmem (k + 1) hk) _ (hsmem k hk.le) hd
    rw [Real.dist_eq] at this
    exact (le_abs_self _).trans this.le
  set ramp : ℕ → ℝ → ℝ := fun k x => max 0 (min 1 ((x - s k) / h)) with hramp
  set g : ℝ → ℝ := fun x => f 0 + ∑ k ∈ Finset.range n, Δ k * ramp k x + η * x with hg
  have ramp_one : ∀ k x, s (k + 1) ≤ x → ramp k x = 1 := by
    intro k x hx
    have : 1 ≤ (x - s k) / h := by
      rw [le_div_iff₀ hpos]
      have : s (k + 1) = s k + h := by simp only [hs]; push_cast; ring
      linarith
    simp only [hramp, min_eq_left this]; norm_num
  have ramp_zero : ∀ k x, x ≤ s k → ramp k x = 0 := by
    intro k x hx
    have : (x - s k) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    simp only [hramp]
    exact max_eq_left ((min_le_right _ _).trans this)
  have ramp_mid : ∀ k x, x ∈ Set.Icc (s k) (s (k + 1)) → ramp k x = (x - s k) / h := by
    intro k x hx
    have h0 : 0 ≤ (x - s k) / h := div_nonneg (by linarith [hx.1]) hpos.le
    have h1 : (x - s k) / h ≤ 1 := by
      rw [div_le_iff₀ hpos]
      have : s (k + 1) = s k + h := by simp only [hs]; push_cast; ring
      linarith [hx.2]
    simp only [hramp, min_eq_right h1, max_eq_right h0]
  have hf0 : f 0 = f (s 0) := by simp [hs]
  -- the formula on a cell
  have cell : ∀ j < n, ∀ x ∈ Set.Icc (s j) (s (j + 1)),
      g x = f (s j) + Δ j * ((x - s j) / h) + η * x := by
    intro j hj x hx
    have hsplit : ∑ k ∈ Finset.range n, Δ k * ramp k x =
        ∑ k ∈ Finset.range j, Δ k * ramp k x + Δ j * ramp j x +
          ∑ k ∈ Finset.Ico (j + 1) n, Δ k * ramp k x := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le j) hj.le,
        Finset.sum_eq_sum_Ico_succ_bot hj, ← Finset.range_eq_Ico]
      ring
    have hA : ∑ k ∈ Finset.range j, Δ k * ramp k x = f (s j) - f (s 0) := by
      rw [← Finset.sum_range_sub (fun k => f (s k))]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [ramp_one k x ((hsmono.monotone (Nat.succ_le_of_lt hk)).trans hx.1), mul_one]
    have hB : ∑ k ∈ Finset.Ico (j + 1) n, Δ k * ramp k x = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [ramp_zero k x (hx.2.trans (hsmono.monotone hk.1)), mul_zero]
    simp only [hg]
    rw [hsplit, hA, hB, ramp_mid j x hx, ← hf0]
    ring
  -- every point of [0, M] lies in a cell
  have incell : ∀ x ∈ Set.Icc 0 M, ∃ j < n, x ∈ Set.Icc (s j) (s (j + 1)) := by
    intro x hx
    by_cases hlt : x < M
    · refine ⟨⌊x / h⌋₊, ?_, ?_, ?_⟩
      · have : x / h < n := by
          rw [div_lt_iff₀ hpos]; simp only [hh]; field_simp; linarith
        exact_mod_cast (Nat.floor_lt (div_nonneg hx.1 hpos.le)).2 this
      · simp only [hs]
        have := Nat.floor_le (div_nonneg hx.1 hpos.le)
        rwa [le_div_iff₀ hpos] at this
      · simp only [hs]
        have := Nat.lt_floor_add_one (x / h)
        rw [div_lt_iff₀ hpos] at this
        push_cast; linarith
    · have hxM : x = M := le_antisymm hx.2 (not_lt.1 hlt)
      refine ⟨n - 1, by omega, ?_, ?_⟩
      · rw [hxM, ← hsn]; exact hsmono.monotone (Nat.sub_le n 1)
      · rw [Nat.sub_add_cancel hnpos, hsn, hxM]
  refine ⟨n, s, g, hnpos, by simp [hs], hsn, hsmono, ?_, ?_, ?_, ?_, ?_⟩
  · -- continuity
    simp only [hg, hramp]
    fun_prop
  · -- strict monotonicity
    have hmon : Monotone fun x => ∑ k ∈ Finset.range n, Δ k * ramp k x := by
      intro x y hxy
      refine Finset.sum_le_sum fun k hk => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hΔnn k (Finset.mem_range.1 hk))
      simp only [hramp]
      exact max_le_max le_rfl (min_le_min le_rfl
        (div_le_div_of_nonneg_right (by linarith) hpos.le))
    intro x y hxy
    simp only [hg]
    have := hmon hxy.le
    have : η * x < η * y := mul_lt_mul_of_pos_left hxy hηpos
    simp only at *
    linarith
  · intro j hj
    refine ⟨Δ j / h + η, f (s j) - Δ j / h * s j, ?_, fun x hx => ?_⟩
    · have := hΔnn j hj; positivity
    · rw [cell j hj x hx]; field_simp; ring
  · refine ⟨η, hηpos, fun x hx => ?_⟩
    have hall : ∀ y, M ≤ y → g y = f M + η * y := by
      intro y hy
      simp only [hg]
      have : ∑ k ∈ Finset.range n, Δ k * ramp k y = f (s n) - f (s 0) := by
        rw [← Finset.sum_range_sub (fun k => f (s k))]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [ramp_one k y ((hsmono.monotone (Nat.succ_le_of_lt hk)).trans (hsn ▸ hy)), mul_one]
      rw [this, hsn, ← hf0]; ring
    rw [hall x hx, hall M le_rfl]; ring
  · intro x hx
    obtain ⟨j, hj, hxj⟩ := incell x hx
    rw [cell j hj x hxj]
    have hsj := hsmem j hj.le
    have hsj1 := hsmem (j + 1) hj
    have hfl : f (s j) ≤ f x := hmono hsj hx hxj.1
    have hfu : f x ≤ f (s (j + 1)) := hmono hx hsj1 hxj.2
    have ht0 : 0 ≤ (x - s j) / h := div_nonneg (by linarith [hxj.1]) hpos.le
    have ht1 : (x - s j) / h ≤ 1 := by
      rw [div_le_iff₀ hpos]
      have : s (j + 1) = s j + h := by simp only [hs]; push_cast; ring
      linarith [hxj.2]
    have hΔj := hΔle j hj
    have hΔ0 := hΔnn j hj
    have hΔdef : Δ j = f (s (j + 1)) - f (s j) := rfl
    have hm1 : Δ j * ((x - s j) / h) ≤ Δ j := by nlinarith
    have hm0 : 0 ≤ Δ j * ((x - s j) / h) := mul_nonneg hΔ0 ht0
    have hηx : η * x ≤ ε / 2 := by rw [← hηM]; exact mul_le_mul_of_nonneg_left hx.2 hηpos.le
    have hηx0 : 0 ≤ η * x := mul_nonneg hηpos.le hx.1
    rw [abs_le]
    constructor <;> linarith
