-- Prove2me | solution 1 for KWPurify.Rate.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:54:59.095255+00:00
-- url     : https://prove2.me/submissions/a546ae08-1090-4ede-bb55-2219c82cbc1f

import Mathlib
import Definitions.hex_fc.hex_7b.Def_KWPurify_Rate_Blocks

/-!
Reindex R = K − j: Φ(K,M,z) = Σ_{j ≤ K} g(K,M,j) z^j with g(K,M,j) = C(K−j,M)/C(K,M).
For j ≤ K, g(K,M,j) = Π_{i<j} (K−i−M)/(K−i) (Pascal-type identity C(n,M)(n+1) = C(n+1,M)(n+1−M)),
and each factor tends to 1 − c as K → ∞, M/K → c. Also 0 ≤ g ≤ 1 since C(K−j,M) ≤ C(K,M).
Dominated convergence for series (bound ‖z‖^j) gives Φ → Σ_j ((1−c)z)^j = 1/(1 − (1−c)z).
-/

open Filter Topology KWPurify.Rate

lemma kw62_cast_sub (a b : ℕ) : ((a - b : ℕ) : ℝ) = max ((a : ℝ) - b) 0 := by
  rcases le_total b a with h | h
  · have : (b : ℝ) ≤ a := by exact_mod_cast h
    rw [Nat.cast_sub h, max_eq_left (by linarith)]
  · have : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, max_eq_right (by linarith)]
    simp

lemma kw62_ratio (K M : ℕ) (hMK : M ≤ K) : ∀ j, j ≤ K →
    ((K - j).choose M : ℝ) / (K.choose M : ℝ) =
      ∏ i ∈ Finset.range j, ((K - i - M : ℕ) : ℝ) / ((K - i : ℕ) : ℝ) := by
  have hC : (K.choose M : ℝ) ≠ 0 := by
    have := Nat.choose_pos hMK
    positivity
  intro j
  induction j with
  | zero => intro _; simp [hC]
  | succ j ih =>
    intro hj
    rw [Finset.prod_range_succ, ← ih (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, K - j = n + 1 := ⟨K - j - 1, by omega⟩
    have h1 : K - (j + 1) = n := by omega
    rw [h1, hn, show n + 1 - M = K - j - M by omega]
    have key := Nat.choose_mul_succ_eq n M
    have key' : (n.choose M : ℝ) * ((n : ℝ) + 1) = ((n + 1).choose M : ℝ) * ((n + 1 - M : ℕ) : ℝ) := by
      exact_mod_cast key
    rw [show n + 1 - M = K - j - M by omega] at key'
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast at hn1 ⊢
    linear_combination key'

lemma kw62_factor (c : ℝ) (K M : ℕ → ℕ) (hK : Tendsto K atTop atTop)
    (hc : Tendsto (fun j => (M j : ℝ) / (K j : ℝ)) atTop (𝓝 c)) (hc1 : c ≤ 1) (i : ℕ) :
    Tendsto (fun n => ((K n - i - M n : ℕ) : ℝ) / ((K n - i : ℕ) : ℝ)) atTop (𝓝 (1 - c)) := by
  have hi : Tendsto (fun n => (i : ℝ) / (K n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).comp hK
  have hlim : Tendsto (fun n => max ((1 - (i : ℝ) / K n - (M n : ℝ) / K n) / (1 - (i : ℝ) / K n)) 0)
      atTop (𝓝 (max ((1 - 0 - c) / (1 - 0)) 0)) := by
    exact (Tendsto.div ((tendsto_const_nhds.sub hi).sub hc) (tendsto_const_nhds.sub hi)
      (by norm_num)).max tendsto_const_nhds
  rw [show max ((1 - 0 - c) / (1 - 0)) 0 = 1 - c by
    rw [max_eq_left] <;> [ring; (simp; linarith)]] at hlim
  refine hlim.congr' ?_
  filter_upwards [hK.eventually_ge_atTop (i + 1)] with n hn
  rw [kw62_cast_sub, kw62_cast_sub, max_eq_left (a := (K n : ℝ) - i)
    (by have : (i : ℝ) + 1 ≤ K n := by exact_mod_cast hn
        linarith)]
  have hKpos : (0 : ℝ) < K n := by
    have : (1 : ℝ) ≤ K n := by exact_mod_cast (show 1 ≤ K n by omega)
    linarith
  have hKi : (0 : ℝ) < (K n : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ K n := by exact_mod_cast hn
    linarith
  rw [← max_div_div_right hKi.le, zero_div]
  congr 1
  field_simp

theorem solution (z : ℂ) (hz : ‖z‖ < 1) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (K M : ℕ → ℕ) (hMK : ∀ j, M j ≤ K j)
    (hM : Tendsto M atTop atTop) (hK : Tendsto K atTop atTop)
    (hc : Tendsto (fun j => (M j : ℝ) / (K j : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun j => binomRatioSum (K j) (M j) z) atTop
      (𝓝 (1 / (1 - (1 - (c : ℂ)) * z))) := by
  set g : ℕ → ℕ → ℝ := fun n j =>
    if j ≤ K n then ((K n - j).choose (M n) : ℝ) / ((K n).choose (M n) : ℝ) else 0 with hg
  set F : ℕ → ℕ → ℂ := fun n j => (g n j : ℂ) * z ^ j with hF
  have hg01 : ∀ n j, 0 ≤ g n j ∧ g n j ≤ 1 := by
    intro n j
    simp only [hg]
    split_ifs
    · have hpos : (0 : ℝ) < (K n).choose (M n) := by
        have := Nat.choose_pos (hMK n); positivity
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hpos]
      exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _)
    · simp
  -- the sum as a series
  have hΦ : ∀ n, binomRatioSum (K n) (M n) z = ∑' j, F n j := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (K n + 1))]
    · unfold binomRatioSum
      have hIcc : ∑ R ∈ Finset.Icc (M n) (K n), ((R.choose (M n) : ℕ) : ℂ) * z ^ (K n - R) =
          ∑ R ∈ Finset.range (K n + 1), ((R.choose (M n) : ℕ) : ℂ) * z ^ (K n - R) := by
        rw [Finset.range_eq_Ico]
        rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le (M n)) (show M n ≤ K n + 1 by
          have := hMK n; omega)]
        rw [Finset.sum_eq_zero (s := Finset.Ico 0 (M n)), zero_add]
        · rfl
        · intro R hR
          simp only [Finset.mem_Ico] at hR
          simp [Nat.choose_eq_zero_of_lt hR.2]
      rw [hIcc, Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      simp only [hF, hg, if_pos (show j ≤ K n by omega)]
      rw [show K n + 1 - 1 - j = K n - j by omega, show K n - (K n - j) = j by omega]
      push_cast
      ring
    · intro j hj
      simp only [Finset.mem_range, not_lt] at hj
      simp [hF, hg, show ¬ j ≤ K n by omega]
  simp_rw [hΦ]
  have hgeo : ‖(1 - (c : ℂ)) * z‖ < 1 := by
    rw [norm_mul]
    have : ‖(1 - (c : ℂ))‖ = 1 - c := by
      rw [show (1 - (c : ℂ)) = ((1 - c : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [this]
    calc (1 - c) * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; linarith
      _ < 1 := by linarith
  rw [one_div, ← tsum_geometric_of_norm_lt_one hgeo]
  refine tendsto_tsum_of_dominated_convergence (bound := fun j => ‖z‖ ^ j)
    (summable_geometric_of_lt_one (norm_nonneg _) hz) ?_ ?_
  · intro j
    have hreal : Tendsto (fun n => g n j) atTop (𝓝 ((1 - c) ^ j)) := by
      have hprod : Tendsto (fun n => ∏ i ∈ Finset.range j,
          ((K n - i - M n : ℕ) : ℝ) / ((K n - i : ℕ) : ℝ)) atTop (𝓝 ((1 - c) ^ j)) := by
        have := tendsto_finset_prod (Finset.range j)
          (fun i _ => kw62_factor c K M hK hc hc1 i)
        simpa [Finset.prod_const, Finset.card_range] using this
      refine hprod.congr' ?_
      filter_upwards [hK.eventually_ge_atTop j] with n hn
      simp only [hg, if_pos hn]
      exact (kw62_ratio (K n) (M n) (hMK n) j hn).symm
    have := ((Complex.continuous_ofReal.tendsto _).comp hreal).mul_const (z ^ j)
    simpa [hF, mul_pow] using this
  · refine Eventually.of_forall fun n j => ?_
    simp only [hF, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hg01 n j).1]
    calc g n j * ‖z‖ ^ j ≤ 1 * ‖z‖ ^ j := by gcongr; exact (hg01 n j).2
      _ = ‖z‖ ^ j := one_mul _
