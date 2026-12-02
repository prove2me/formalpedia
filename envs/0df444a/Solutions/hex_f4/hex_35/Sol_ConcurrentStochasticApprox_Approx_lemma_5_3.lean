-- Prove2me | solution 1 for ConcurrentStochasticApprox.Approx.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:25:25.976609+00:00
-- url     : https://prove2.me/submissions/83a920c6-f500-4f6b-ad80-0543a718d948

import Mathlib
import Definitions.hex_5c.hex_c7.Def_ConcurrentStochasticApprox_Approx_PowerSeries

section
open Finset

namespace ConcurrentStochasticApprox.Approx.Dev.P53
open ConcurrentStochasticApprox.Approx

noncomputable def N (x : ℝ) (i : ℕ) : ℕ := ⌊(2:ℝ)^i * x⌋₊

lemma digit_eq (x : ℝ) (i : ℕ) : binDigit x i = N x i % 2 := by
  unfold binDigit N
  rw [Int.floor_toNat]

lemma rec (x : ℝ) (hx : 0 ≤ x) (i : ℕ) : N x (i+1) = 2 * N x i + N x (i+1) % 2 := by
  have h : N x i = N x (i+1) / 2 := by
    unfold N
    have : (2:ℝ)^i * x = (2:ℝ)^(i+1) * x / ((2:ℕ):ℝ) := by
      push_cast; rw [pow_succ]; field_simp
    rw [this, Nat.floor_div_natCast]
  omega

lemma zero_of (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (K : ℕ) (h : ∀ i < K, binDigit x i = 0) :
    ∀ i < K, N x i = 0 := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h0 := h 0 hi
    rw [digit_eq] at h0
    have : N x 0 ≤ 1 := by
      unfold N; simp only [pow_zero, one_mul]
      exact Nat.floor_le_one_of_le_one hx1
    omega
  | succ i ih =>
    intro hi
    have := rec x hx0 i
    have h1 := h (i+1) hi
    rw [digit_eq] at h1
    have := ih (by omega)
    omega

lemma exists_one (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : ∃ i, binDigit x i = 1 := by
  by_contra hcon
  push Not at hcon
  have hz := zero_of x hx0.le hx1 (Nat.find (pow_unbounded_of_one_lt (1/x) (by norm_num : (1:ℝ) < 2)) + 1)
    (fun i _ => by have := hcon i; rw [digit_eq] at this ⊢; omega)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1/x) (by norm_num : (1:ℝ) < 2)
  have := zero_of x hx0.le hx1 (m+1) (fun i _ => by have := hcon i; rw [digit_eq] at this ⊢; omega) m (by omega)
  unfold N at this
  have h2 : (2:ℝ)^m * x < 1 := Nat.floor_eq_zero.mp this
  rw [div_lt_iff₀ hx0] at hm
  linarith

lemma firstOne_spec (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    binDigit x (firstOne x) = 1 ∧ ∀ i < firstOne x, binDigit x i = 0 := by
  have hne : {i | binDigit x i = 1}.Nonempty := exists_one x hx0 hx1
  refine ⟨Nat.sInf_mem hne, fun i hi => ?_⟩
  have := Nat.notMem_of_lt_sInf hi
  simp only [Set.mem_setOf_eq] at this
  rw [digit_eq] at this ⊢; omega

lemma N_first (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : N x (firstOne x) = 1 := by
  obtain ⟨h1, h0⟩ := firstOne_spec x hx0 hx1
  generalize hk : firstOne x = k at h1 h0
  rw [digit_eq] at h1
  cases k with
  | zero =>
    have : N x 0 ≤ 1 := by
      unfold N; simp only [pow_zero, one_mul]
      exact Nat.floor_le_one_of_le_one hx1
    omega
  | succ j =>
    have hz := zero_of x hx0.le hx1 (j+1) h0 j (by omega)
    have := rec x hx0.le j
    omega

lemma partial_sum (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (k : ℕ) (hk : N x k = 1) (j : ℕ) :
    ∑ i ∈ Finset.Ico k (k + j + 1), (binDigit x i : ℝ) * (1/2:ℝ)^i = (N x (k+j) : ℝ) / 2^(k+j) := by
  induction j with
  | zero =>
    simp [hk, digit_eq]
  | succ j ih =>
    rw [show k + (j+1) + 1 = (k+j+1) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih]
    have := rec x hx0.le (k+j)
    rw [digit_eq, show k + (j+1) = k + j + 1 by ring]
    have h2 : (N x (k+j+1) : ℝ) = 2 * N x (k+j) + (N x (k+j+1) % 2 : ℕ) := by exact_mod_cast this
    rw [h2, one_div, inv_pow]
    field_simp
    ring


lemma trunc_eq (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    trunc ℓ x = (N x (firstOne x + (ℓ - 1)) : ℝ) / 2 ^ (firstOne x + (ℓ - 1)) := by
  unfold trunc
  have := partial_sum x hx0 hx1 (firstOne x) (N_first x hx0 hx1) (ℓ - 1)
  rw [show firstOne x + ℓ = firstOne x + (ℓ - 1) + 1 by omega]
  exact this

theorem sumtl (s : Finset ℕ) (f : ℕ → ℝ) : (s.toList.map f).sum = ∑ i ∈ s, f i := by
  rw [Finset.sum_eq_multiset_sum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

lemma trunc_mem (ℓ B : ℕ) (x : ℝ) (k : ℕ) (hk : k = firstOne x)
    (hkB : k + ℓ ≤ 2 ^ B) :
    trunc ℓ x ∈ Fplus ℓ B := by
  classical
  have hsum : trunc ℓ x = ∑ i ∈ (Finset.Ico k (k+ℓ)).filter (fun i => binDigit x i = 1), (1/2:ℝ)^i := by
    unfold trunc
    rw [← hk, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : binDigit x i = 0 ∨ binDigit x i = 1 := by rw [digit_eq]; omega
    rcases this with h | h <;> simp [h]
  refine ⟨⟨(((Finset.Ico k (k+ℓ)).filter (fun i => binDigit x i = 1)).toList.map (fun i => (false, i))), ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [List.length_map, Finset.length_toList]
    calc _ ≤ (Finset.Ico k (k+ℓ)).card := Finset.card_filter_le _ _
      _ = ℓ := by simp
  · intro p hp
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨i, ⟨⟨_, hi⟩, _⟩, rfl⟩ := hp
    simp only; omega
  · rw [hsum, psVal, List.map_map]
    rw [show ((fun p : Bool × ℕ => (if p.1 then (-1:ℝ) else 1) * (1/2:ℝ)^p.2) ∘ fun i : ℕ => (false, i)) = fun i => (1/2:ℝ)^i by
      funext i; simp]
    exact sumtl _ _
  · rw [hsum]; exact Set.mem_Ici.mpr <| Finset.sum_nonneg (fun i _ => by positivity)


end ConcurrentStochasticApprox.Approx.Dev.P53

namespace ConcurrentStochasticApprox.Approx
open Dev.P53

theorem chk_lemma_5_3 (ℓ B : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓB : ℓ ≤ 2 ^ B) (x : ℝ)
    (hx0 : (2 : ℝ) ^ ((ℓ : ℤ) - 2 ^ B) < x) (hx1 : x ≤ 1) :
    trunc ℓ x ∈ Fplus ℓ B ∧ trunc ℓ x ≤ x ∧
      rel x (trunc ℓ x) ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 - (ℓ : ℤ))) ∧
      (1 - (2 : ℝ) ^ (1 - (ℓ : ℤ))) * x ≤ trunc ℓ x := by
  have hxpos : 0 < x := lt_of_le_of_lt (by positivity) hx0
  set k := firstOne x with hk
  have hNk := N_first x hxpos hx1
  rw [← hk] at hNk
  -- 1 ≤ 2^k x < 2
  have hb : (1:ℝ) ≤ 2^k * x ∧ 2^k * x < 2 := by
    have := (Nat.floor_eq_iff (by positivity : (0:ℝ) ≤ 2^k * x)).mp hNk
    norm_num at this
    exact ⟨this.1, by linarith [this.2]⟩
  have hkB : k + ℓ ≤ 2 ^ B := by
    have h1 : x < (2:ℝ)^(1 - (k:ℤ)) := by
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, lt_div_iff₀ (by positivity)]
      linarith [hb.2]
    have h2 : (2:ℝ)^((ℓ:ℤ) - 2^B) < (2:ℝ)^(1 - (k:ℤ)) := hx0.trans h1
    have h3 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h2
    have : ((k + ℓ : ℕ) : ℤ) < (2:ℤ)^B + 1 := by push_cast; omega
    have : k + ℓ < 2^B + 1 := by exact_mod_cast this
    omega
  have hmem := trunc_mem ℓ B x k hk hkB
  have heq := trunc_eq ℓ hℓ1 x hxpos hx1
  rw [← hk] at heq
  set M := k + (ℓ - 1) with hM
  set T := N x M with hT
  have hq : (0:ℝ) < 2^M := by positivity
  have hTle : (T:ℝ) ≤ 2^M * x := Nat.floor_le (by positivity)
  have hTlt : 2^M * x < T + 1 := Nat.lt_floor_add_one _
  have hTge : (2:ℝ)^(ℓ-1) ≤ T := by
    have h : (2^(ℓ-1) : ℕ) ≤ ⌊(2:ℝ)^M * x⌋₊ := by
      apply Nat.le_floor
      have : (2:ℝ)^M = 2^k * 2^(ℓ-1) := by rw [hM, pow_add]
      push_cast
      rw [this]; nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) (ℓ-1), hb.1]
    have h' : (2^(ℓ-1) : ℕ) ≤ T := h
    exact_mod_cast h'
  have h2M : (2:ℝ)^M = 2^k * 2^(ℓ-1) := by rw [hM, pow_add]
  have htr_le : trunc ℓ x ≤ x := by
    rw [heq, div_le_iff₀ hq]; linarith
  have hdiff : x - trunc ℓ x < 1 / 2^M := by
    rw [heq, show x - (T:ℝ)/2^M = (2^M*x - T)/2^M by field_simp]
    exact div_lt_div_of_pos_right (by linarith) hq
  have htr_ge : 1 / 2^k ≤ trunc ℓ x := by
    rw [heq, le_div_iff₀ hq, h2M]
    have : (1:ℝ)/2^k * (2^k * 2^(ℓ-1)) = 2^(ℓ-1) := by field_simp
    rw [this]; exact hTge
  have hx_ge : 1 / (2:ℝ)^k ≤ x := by
    rw [div_le_iff₀ (by positivity)]; linarith [hb.1]
  have hz : (2:ℝ)^(1-(ℓ:ℤ)) = 1/2^(ℓ-1) := by
    rw [show (1:ℤ)-ℓ = -((ℓ-1 : ℕ):ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (2:ℝ)^(1-(ℓ:ℤ)) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; positivity
  rw [← he] at hz ⊢
  have hM' : 1 / (2:ℝ)^M = e * (1 / 2^k) := by
    rw [hz, h2M]; field_simp
  have htrpos : 0 < trunc ℓ x := lt_of_lt_of_le (by positivity) htr_ge
  refine ⟨hmem, htr_le, ?_, ?_⟩
  · unfold rel
    rw [if_neg (by intro h; exact absurd h.1 hxpos.ne'), if_neg (by intro h; rcases h with h | h; exact hxpos.ne' h; exact htrpos.ne' h)]
    apply ENNReal.ofReal_le_ofReal
    have hmax : max (x / trunc ℓ x) (trunc ℓ x / x) = x / trunc ℓ x := by
      apply max_eq_left
      rw [div_le_div_iff₀ hxpos htrpos]; nlinarith
    rw [hmax, div_sub_one htrpos.ne', div_le_iff₀ htrpos]
    have := mul_le_mul_of_nonneg_left htr_ge he0
    nlinarith
  · have := mul_le_mul_of_nonneg_left hx_ge he0
    nlinarith

end ConcurrentStochasticApprox.Approx
end

theorem solution : type_of% @ConcurrentStochasticApprox.Approx.chk_lemma_5_3 := @ConcurrentStochasticApprox.Approx.chk_lemma_5_3
