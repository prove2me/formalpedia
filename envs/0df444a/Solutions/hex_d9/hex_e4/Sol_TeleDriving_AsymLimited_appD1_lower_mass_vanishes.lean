-- Prove2me | solution 1 for TeleDriving.AsymLimited.appD1_lower_mass_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T18:02:15.72898+00:00
-- url     : https://prove2.me/submissions/93f334ef-9415-4eba-b58a-1d793d3a2267

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
import Definitions.hex_a0.hex_6a.Def_TeleDriving_AsymLimited_Aux
set_option autoImplicit false
namespace TeleDriving.AsymLimited
open TeleDriving.ScarceFleet

lemma rho_ge (s lam α : ℝ) (hs : 0 < s) (hα : 0 < α) (m : ℕ) (hm : (m : ℝ) ≤ α * lam * s)
    (k : ℝ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hl : 0 < lam) :
    1 / α ≤ rho (muBesbes s) lam m k := by
  have hk0 : 0 < k := by linarith
  have hsq : 0 < Real.sqrt ((m:ℝ) - k + 1) := Real.sqrt_pos.2 (by linarith)
  have ht : s ≤ s / Real.sqrt ((m:ℝ) - k + 1) + s := by
    have := div_pos hs hsq; linarith
  have ht0 : 0 < s / Real.sqrt ((m:ℝ) - k + 1) + s := by linarith
  unfold rho muBesbes
  rw [show lam / (k * (1 / (s / Real.sqrt ((m:ℝ) - k + 1) + s)))
      = lam * (s / Real.sqrt ((m:ℝ) - k + 1) + s) / k by field_simp]
  rw [div_le_div_iff₀ hα hk0]
  have : α * lam * s ≤ α * lam * (s / Real.sqrt ((m:ℝ) - k + 1) + s) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  nlinarith

lemma weight_succ' (mu : ℕ → ℝ → ℝ) (lam : ℝ) (m i : ℕ) :
    weight mu lam m (i + 1) = weight mu lam m i * rho mu lam m ((i + 1 : ℕ) : ℝ) := by
  unfold weight
  exact Finset.prod_Icc_succ_top (by omega) _

lemma weight_grow (s lam α : ℝ) (hs : 0 < s) (hα : 0 < α) (m : ℕ) (hm : (m : ℝ) ≤ α * lam * s)
    (hl : 0 < lam) : ∀ d i : ℕ, i + d ≤ m → 0 < weight (muBesbes s) lam m i →
      0 < weight (muBesbes s) lam m (i + d) ∧
      weight (muBesbes s) lam m i * (1 / α) ^ d ≤ weight (muBesbes s) lam m (i + d) := by
  intro d
  induction d with
  | zero => intro i _ h; simpa using h
  | succ d ih =>
    intro i hi h
    obtain ⟨h1, h2⟩ := ih i (by omega) h
    have hr := rho_ge s lam α hs hα m hm ((i + d + 1 : ℕ) : ℝ) (by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) (i+d))])
      (by exact_mod_cast (by omega : i + d + 1 ≤ m)) hl
    have hα1 : 0 < 1 / α := by positivity
    have e : weight (muBesbes s) lam m (i + (d + 1)) =
        weight (muBesbes s) lam m (i + d) * rho (muBesbes s) lam m ((i + d + 1 : ℕ) : ℝ) :=
      weight_succ' _ _ _ _
    rw [e]
    refine ⟨mul_pos h1 (lt_of_lt_of_le hα1 hr), ?_⟩
    calc weight (muBesbes s) lam m i * (1 / α) ^ (d + 1)
        = (weight (muBesbes s) lam m i * (1 / α) ^ d) * (1 / α) := by ring
      _ ≤ _ := mul_le_mul h2 hr hα1.le h1.le

lemma weight_pos' (s lam α : ℝ) (hs : 0 < s) (hα : 0 < α) (m : ℕ) (hm : (m : ℝ) ≤ α * lam * s)
    (hl : 0 < lam) (i : ℕ) (hi : i ≤ m) : 0 < weight (muBesbes s) lam m i := by
  have h0 : weight (muBesbes s) lam m 0 = 1 := by simp [weight]
  have := weight_grow s lam α hs hα m hm hl i 0 (by omega) (by rw [h0]; norm_num)
  simpa using this.1


lemma sum_bound (s lam α : ℝ) (hs : 0 < s) (hα : 0 < α) (hα1 : α < 1) (m : ℕ)
    (hm : (m : ℝ) ≤ α * lam * s) (hl : 0 < lam) (N z : ℕ) (hzN : z ≤ N) (hN1 : 1 ≤ N) (hNm : N ≤ m) :
    ∑ i ∈ Finset.range (z + 1), piMN (muBesbes s) lam m N i ≤ ((z : ℝ) + 1) * α ^ (N - z) := by
  have wp := weight_pos' s lam α hs hα m hm hl
  obtain ⟨hNp, hNg⟩ := weight_grow s lam α hs hα m hm hl (N - z) z (by omega) (wp z (by omega))
  rw [show z + (N - z) = N by omega] at hNp hNg
  have hD : weight (muBesbes s) lam m N ≤ 1 + ∑ i ∈ Finset.Icc 1 N, weight (muBesbes s) lam m i := by
    have : weight (muBesbes s) lam m N ≤ ∑ i ∈ Finset.Icc 1 N, weight (muBesbes s) lam m i :=
      Finset.single_le_sum (f := fun i => weight (muBesbes s) lam m i)
        (fun i hi => (wp i (by have := (Finset.mem_Icc.1 hi).2; omega)).le)
        (Finset.mem_Icc.2 ⟨hN1, le_refl _⟩)
    linarith
  have hD0 : 0 < 1 + ∑ i ∈ Finset.Icc 1 N, weight (muBesbes s) lam m i := lt_of_lt_of_le hNp hD
  have hmono : ∀ i ∈ Finset.range (z + 1), piMN (muBesbes s) lam m N i ≤ α ^ (N - z) := by
    intro i hi
    have hiz : i ≤ z := by have := Finset.mem_range.1 hi; omega
    unfold piMN
    rw [div_le_iff₀ hD0]
    obtain ⟨_, hg⟩ := weight_grow s lam α hs hα m hm hl (z - i) i (by omega) (wp i (by omega))
    rw [show i + (z - i) = z by omega] at hg
    have h1 : 1 ≤ (1 / α) ^ (z - i) := one_le_pow₀ (by rw [le_div_iff₀ hα]; linarith)
    have hwi : weight (muBesbes s) lam m i ≤ weight (muBesbes s) lam m z := by
      have := wp i (by omega)
      nlinarith
    have hpow : α ^ (N - z) * (1 / α) ^ (N - z) = 1 := by
      rw [← mul_pow, mul_one_div_cancel hα.ne', one_pow]
    have hαp : 0 < α ^ (N - z) := pow_pos hα _
    calc weight (muBesbes s) lam m i ≤ weight (muBesbes s) lam m z := hwi
      _ = α ^ (N - z) * (weight (muBesbes s) lam m z * (1 / α) ^ (N - z)) := by
          rw [← mul_assoc, mul_comm (α ^ (N - z)), mul_assoc, hpow, mul_one]
      _ ≤ α ^ (N - z) * (1 + ∑ i ∈ Finset.Icc 1 N, weight (muBesbes s) lam m i) :=
          mul_le_mul_of_nonneg_left (hNg.trans hD) hαp.le
  calc _ ≤ ∑ i ∈ Finset.range (z + 1), α ^ (N - z) := Finset.sum_le_sum hmono
    _ = _ := by simp [mul_comm]


lemma H_le (s lam : ℝ) (hs : 0 < s) (hl : 0 < lam) (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    H s lam m x ≤ x / (lam * s) := by
  unfold H rho muBesbes
  rw [one_div_div]
  have h0 : 0 ≤ s / Real.sqrt ((m:ℝ) - x + 1) := div_nonneg hs.le (Real.sqrt_nonneg _)
  have h1 : 1 / (s / Real.sqrt ((m:ℝ) - x + 1) + s) ≤ 1 / s :=
    one_div_le_one_div_of_le hs (by linarith)
  rw [show x / (lam * s) = x * (1 / s) / lam by field_simp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hx) hl.le

lemma H_m (s lam : ℝ) (hs : 0 < s) (hl : 0 < lam) (m : ℕ) :
    H s lam m (m : ℝ) = m / (2 * lam * s) := by
  unfold H rho muBesbes
  rw [one_div_div]
  rw [show (m:ℝ) - m + 1 = 1 by ring, Real.sqrt_one]
  field_simp
  ring

lemma tend_g (α ε : ℝ) (hα : 0 < α) (hα1 : α < 1) (he : 0 < ε) :
    Filter.Tendsto (fun x : ℝ => (x + 1) * α ^ (ε * x - 1)) Filter.atTop (nhds 0) := by
  have hlog : Real.log α < 0 := Real.log_neg hα hα1
  set b := -(ε * Real.log α) with hb
  have hb0 : 0 < b := by rw [hb]; nlinarith
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 b hb0
  have h2 : Filter.Tendsto (fun x : ℝ => Real.exp (-(b * x))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop hb0)
  have h3 := (h1.add h2).mul_const (Real.exp (-Real.log α))
  rw [zero_add, zero_mul] at h3
  refine h3.congr (fun x => ?_)
  rw [Real.rpow_def_of_pos hα, Real.rpow_one]
  have : Real.log α * (ε * x - 1) = -(b * x) + -Real.log α := by rw [hb]; ring
  rw [this, Real.exp_add]
  have : -b * x = -(b * x) := by ring
  rw [this]; ring

theorem main (s alpha : ℝ) (hs : 0 < s) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (nstar : ℝ → ℝ)
    (hn : ∀ᶠ lam in Filter.atTop,
      nstar lam ∈ Set.Icc (0 : ℝ) (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      IsMaxOn (H s lam (TeleDriving.ScarceFleet.mLam alpha s lam)) (Set.Icc (0 : ℝ) (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ)) (nstar lam))
    (eps : ℝ) (heps0 : 0 < eps) (heps1 : eps < 1) :
    Filter.Tendsto
      (fun lam : ℝ => ∑ i ∈ Finset.range (⌊(1 - eps) * nstar lam⌋₊ + 1),
        TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊nstar lam⌋₊ i)
      Filter.atTop (nhds 0) := by
  have hlam : ∀ᶠ lam : ℝ in Filter.atTop, 0 < lam := Filter.eventually_gt_atTop 0
  have hmb : ∀ᶠ lam : ℝ in Filter.atTop, (alpha * lam * s - 1) / 2 ≤ nstar lam := by
    filter_upwards [hn, hlam] with lam ⟨hmem, hmax⟩ hl
    have hmlt : alpha * lam * s - 1 < (mLam alpha s lam : ℝ) := by
      have := Nat.lt_floor_add_one (alpha * lam * s)
      unfold mLam; linarith
    have hm0 : (0 : ℝ) ≤ mLam alpha s lam := Nat.cast_nonneg _
    have hmem' : ((mLam alpha s lam : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) (mLam alpha s lam : ℝ) :=
      ⟨hm0, le_refl _⟩
    have h1 := hmax hmem'
    simp only [Set.mem_setOf_eq] at h1
    have h2 := H_le s lam hs hl (mLam alpha s lam) (nstar lam) hmem.1
    rw [H_m s lam hs hl] at h1
    have h3 : (mLam alpha s lam : ℝ) / (2 * lam * s) ≤ nstar lam / (lam * s) := h1.trans h2
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h3
    have hls : 0 < lam * s := mul_pos hl hs
    nlinarith
  have hlin : Filter.Tendsto (fun lam : ℝ => (alpha * lam * s - 1) / 2) Filter.atTop Filter.atTop := by
    have : Filter.Tendsto (fun lam : ℝ => alpha * s * lam) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop (mul_pos ha0 hs)
    have h2 := Filter.tendsto_atTop_add_const_right _ (-1 : ℝ) this
    have h3 := h2.atTop_div_const (by norm_num : (0:ℝ) < 2)
    refine h3.congr (fun lam => ?_)
    ring
  have hnat : Filter.Tendsto nstar Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono' _ hmb hlin
  have hg := (tend_g alpha eps ha0 ha1 heps0).comp hnat
  have hx1 := hnat.eventually_ge_atTop 1
  have key : ∀ᶠ lam : ℝ in Filter.atTop,
      0 ≤ ∑ i ∈ Finset.range (⌊(1 - eps) * nstar lam⌋₊ + 1),
        piMN (muBesbes s) lam (mLam alpha s lam) ⌊nstar lam⌋₊ i ∧
      ∑ i ∈ Finset.range (⌊(1 - eps) * nstar lam⌋₊ + 1),
        piMN (muBesbes s) lam (mLam alpha s lam) ⌊nstar lam⌋₊ i ≤
        (nstar lam + 1) * alpha ^ (eps * nstar lam - 1) := by
    filter_upwards [hn, hlam, hx1] with lam ⟨hmem, _⟩ hl hx
    set m := mLam alpha s lam with hmdef
    set x := nstar lam with hxdef
    have hm : (m : ℝ) ≤ alpha * lam * s := by
      unfold mLam at hmdef
      rw [hmdef]; exact Nat.floor_le (by positivity)
    have hNm : ⌊x⌋₊ ≤ m := Nat.floor_le_of_le hmem.2
    have hzN : ⌊(1 - eps) * x⌋₊ ≤ ⌊x⌋₊ :=
      Nat.floor_le_floor (by nlinarith [hmem.1])
    have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have wp := weight_pos' s lam alpha hs ha0 m hm hl
    have hD0 : 0 < 1 + ∑ i ∈ Finset.Icc 1 ⌊x⌋₊, weight (muBesbes s) lam m i := by
      have : 0 ≤ ∑ i ∈ Finset.Icc 1 ⌊x⌋₊, weight (muBesbes s) lam m i :=
        Finset.sum_nonneg (fun i hi => (wp i (by have := (Finset.mem_Icc.1 hi).2; omega)).le)
      linarith
    refine ⟨Finset.sum_nonneg (fun i hi => ?_), ?_⟩
    · unfold piMN
      exact div_nonneg (wp i (by have := Finset.mem_range.1 hi; omega)).le hD0.le
    · refine (sum_bound s lam alpha hs ha0 ha1 m hm hl ⌊x⌋₊ ⌊(1 - eps) * x⌋₊ hzN hN1 hNm).trans ?_
      have hz : (⌊(1 - eps) * x⌋₊ : ℝ) ≤ (1 - eps) * x := Nat.floor_le (by nlinarith [hmem.1])
      have hN : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have hz2 : (⌊(1 - eps) * x⌋₊ : ℝ) + 1 ≤ x + 1 := by nlinarith [hmem.1]
      have hpow : alpha ^ (⌊x⌋₊ - ⌊(1 - eps) * x⌋₊) ≤ alpha ^ (eps * x - 1) := by
        rw [← Real.rpow_natCast, Nat.cast_sub hzN]
        exact Real.rpow_le_rpow_of_exponent_ge ha0 ha1.le (by linarith)
      exact mul_le_mul hz2 hpow (pow_pos ha0 _).le (by linarith [hmem.1])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [key] with lam h using h.1
  · filter_upwards [key] with lam h using h.2

end TeleDriving.AsymLimited

theorem solution (s alpha : ℝ) (hs : 0 < s) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (nstar : ℝ → ℝ)
    (hn : ∀ᶠ lam in Filter.atTop,
      nstar lam ∈ Set.Icc (0 : ℝ) (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      IsMaxOn (TeleDriving.AsymLimited.H s lam (TeleDriving.ScarceFleet.mLam alpha s lam)) (Set.Icc (0 : ℝ) (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ)) (nstar lam))
    (eps : ℝ) (heps0 : 0 < eps) (heps1 : eps < 1) :
    Filter.Tendsto
      (fun lam : ℝ => ∑ i ∈ Finset.range (⌊(1 - eps) * nstar lam⌋₊ + 1),
        TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊nstar lam⌋₊ i)
      Filter.atTop (nhds 0) :=
  TeleDriving.AsymLimited.main s alpha hs ha0 ha1 nstar hn eps heps0 heps1
