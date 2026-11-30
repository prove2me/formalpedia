-- Prove2me | solution 1 for LL_Decomp1543a.squarefree_dyadic
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T02:17:59.074373+00:00
-- url     : https://prove2.me/submissions/6c95fcf4-2652-41d7-9307-615502b7716f

import Mathlib
import Definitions.hex_d8.hex_53.Def_LL_Decomp1543a_tBlock

open Real Finset ArithmeticFunction

namespace Sol_LL_Decomp1543a_sqf

open Real Finset ArithmeticFunction LL_Decomp1543a
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

/-! ### The identity `|μ n| = ∑_{d² ∣ n} μ d` -/

lemma sq_dvd_iff {a b d : ℕ} (ha : Squarefree a) (hb : 0 < b) :
    d * d ∣ b ^ 2 * a ↔ d ∣ b := by
  constructor
  · intro h
    have ha0 : a ≠ 0 := ha.ne_zero
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exfalso
        have : b ^ 2 * a = 0 := by simpa using h
        rcases mul_eq_zero.mp this with h1 | h1
        · exact (pow_pos hb 2).ne' h1
        · exact ha0 h1
      · exact hd
    obtain ⟨d', b', hcop, hdd, hbb⟩ := Nat.exists_coprime d b
    set g := Nat.gcd d b with hg
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hd
    have h2 : (d' * d') * (g * g) ∣ (b' * b' * a) * (g * g) := by
      have e1 : d * d = (d' * d') * (g * g) := by rw [hdd]; ring
      have e2 : b ^ 2 * a = (b' * b' * a) * (g * g) := by rw [hbb]; ring
      rw [← e1, ← e2]; exact h
    have h3 : d' * d' ∣ b' * b' * a :=
      Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hgpos hgpos) h2
    have hcop2 : Nat.Coprime (d' * d') (b' * b') :=
      Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop hcop) (Nat.Coprime.mul_right hcop hcop)
    have h4 : d' * d' ∣ a := hcop2.dvd_of_dvd_mul_left (by simpa [mul_assoc] using h3)
    have h5 : IsUnit d' := ha d' h4
    rw [Nat.isUnit_iff] at h5
    rw [hdd, h5, one_mul]
    exact Nat.gcd_dvd_right d b
  · intro h
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * c * a, by ring⟩

lemma sum_moebius_divisors (b : ℕ) :
    ∑ d ∈ b.divisors, μ d = if b = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ => f b) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply] at this
  rw [this, one_apply]

lemma abs_moebius_eq_sum {n : ℕ} (hn : 0 < n) :
    |μ n| = ∑ d ∈ n.divisors.filter (fun d => d * d ∣ n), μ d := by
  obtain ⟨a, b, ha0, hb0, hab, ha⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hfil : n.divisors.filter (fun d => d * d ∣ n) = b.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    rw [← hab, sq_dvd_iff ha hb0]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, hb0.ne'⟩
    · rintro ⟨h, -⟩
      refine ⟨⟨dvd_trans h ⟨b * a, by ring⟩, ?_⟩, h⟩
      rw [hab]; exact hn.ne'
  rw [hfil, sum_moebius_divisors, abs_moebius]
  have hsq : Squarefree n ↔ b = 1 := by
    constructor
    · intro hs
      have : b * b ∣ n := ⟨a, by rw [← hab]; ring⟩
      exact Nat.isUnit_iff.mp (hs b this)
    · rintro rfl; simpa [← hab] using ha
  by_cases h : b = 1
  · rw [if_pos (hsq.mpr h), if_pos h]
  · rw [if_neg (fun hs => h (hsq.mp hs)), if_neg h]

/-! ### Counting multiples in an interval -/

lemma card_filter_dvd_Ioc {A B k : ℕ} (hAB : A ≤ B) :
    ((Ioc A B).filter (fun t => k ∣ t)).card = B / k - A / k := by
  have hsub : (Ioc 0 A).filter (fun t => k ∣ t) ⊆ (Ioc 0 B).filter (fun t => k ∣ t) := by
    intro t ht
    simp only [mem_filter, mem_Ioc] at ht ⊢
    exact ⟨⟨ht.1.1, le_trans ht.1.2 hAB⟩, ht.2⟩
  have hdiff : (Ioc A B).filter (fun t => k ∣ t) =
      (Ioc 0 B).filter (fun t => k ∣ t) \ (Ioc 0 A).filter (fun t => k ∣ t) := by
    ext t
    simp only [mem_filter, mem_Ioc, mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨by omega, h2⟩, h3⟩, fun h => by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨⟨?_, h2⟩, h3⟩
      by_contra hc
      exact h4 ⟨⟨h1, by omega⟩, h3⟩
  rw [hdiff, card_sdiff, inter_eq_left.mpr hsub, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]

/-- floor difference bound -/
lemma floor_diff_bound {y : ℝ} (hy : 0 ≤ y) :
    |((⌊2 * y⌋₊ : ℝ) - (⌊y⌋₊ : ℝ)) - y| ≤ 1 := by
  have h1 := Nat.floor_le (by linarith : (0:ℝ) ≤ 2 * y)
  have h2 := Nat.lt_floor_add_one (2 * y)
  have h3 := Nat.floor_le hy
  have h4 := Nat.lt_floor_add_one y
  rw [abs_le]; constructor <;> linarith

/-! ### The Möbius series -/

def f (n : ℕ) : ℝ := (μ n : ℝ) / (n : ℝ) ^ 2

lemma f_abs_le (n : ℕ) : |f n| ≤ 1 / (n : ℝ) ^ 2 := by
  unfold f
  rw [abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have := abs_moebius_le_one (n := n)
  rw [← Int.cast_abs]; exact_mod_cast this

lemma f_summable : Summable f :=
  Summable.of_norm_bounded (Real.summable_one_div_nat_pow.mpr one_lt_two) (fun n => by
    rw [Real.norm_eq_abs]; exact f_abs_le n)

lemma tsum_f : ∑' n, f n = 6 / π ^ 2 := by
  have h1 := LSeries_one_mul_Lseries_moebius (s := 2) (by norm_num)
  rw [LSeries_one_eq_riemannZeta (by norm_num), riemannZeta_two] at h1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : LSeries (fun n => ((μ n : ℤ) : ℂ)) 2 = 6 / (π : ℂ) ^ 2 := by
    field_simp at h1 ⊢
    linear_combination h1
  have h3 : LSeries (fun n => ((μ n : ℤ) : ℂ)) 2 = ((∑' n, f n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1; ext n
    rw [LSeries.term_def]
    unfold f
    split_ifs with hn
    · subst hn; simp
    · rw [Complex.cpow_two]; push_cast; ring
  rw [h3] at h2
  exact_mod_cast h2

lemma tail_inv_sq (D : ℕ) (hD : 1 ≤ D) (n : ℕ) :
    ∑ i ∈ range n, 1 / ((i + D + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (D : ℝ) - 1 / ((D + n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hx : (0 : ℝ) < ((D + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D + n)
    have key : 1 / ((n + D + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((D + n : ℕ) : ℝ) - 1 / ((D + (n + 1) : ℕ) : ℝ) := by
      have e1 : ((n + D + 1 : ℕ) : ℝ) = ((D + n : ℕ) : ℝ) + 1 := by push_cast; ring
      have e2 : ((D + (n + 1) : ℕ) : ℝ) = ((D + n : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e1, e2]
      set x := ((D + n : ℕ) : ℝ)
      rw [div_sub_div _ _ hx.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma tail_summable (D : ℕ) : Summable (fun i : ℕ => 1 / ((i + D + 1 : ℕ) : ℝ) ^ 2) := by
  have := (summable_nat_add_iff (D + 1)).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa [Nat.add_assoc] using this

lemma partial_f_le (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Icc 1 D, f d ≤ 6 / π ^ 2 + 1 / (D : ℝ) := by
  have hsplit := Summable.sum_add_tsum_nat_add (D + 1) f_summable
  rw [tsum_f] at hsplit
  have hIcc : ∑ d ∈ Icc 1 D, f d = ∑ d ∈ range (D + 1), f d := by
    apply sum_subset
    · intro x hx; simp only [mem_Icc] at hx; simp only [mem_range]; omega
    · intro x hx hnx
      have : x = 0 := by simp only [mem_Icc, mem_range] at hx hnx; omega
      subst this; simp [f]
  have hs1 : Summable (fun i : ℕ => -f (i + (D + 1))) :=
    ((summable_nat_add_iff (D + 1)).mpr f_summable).neg
  have hle : ∑' i : ℕ, -f (i + (D + 1)) ≤ ∑' i : ℕ, 1 / ((i + D + 1 : ℕ) : ℝ) ^ 2 := by
    apply Summable.tsum_le_tsum _ hs1 (tail_summable D)
    intro i
    have h := f_abs_le (i + (D + 1))
    have e : ((i + (D + 1) : ℕ) : ℝ) = ((i + D + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e] at h
    linarith [neg_abs_le (f (i + (D + 1))), le_abs_self (f (i + (D + 1))), neg_le_abs (f (i + (D + 1)))]
  have htail : ∑' i : ℕ, 1 / ((i + D + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (D : ℝ) := by
    apply Real.tsum_le_of_sum_range_le (fun i => by positivity)
    intro n
    have := tail_inv_sq D hD n
    have : (0 : ℝ) ≤ 1 / ((D + n : ℕ) : ℝ) := by positivity
    linarith
  rw [tsum_neg] at hle
  rw [hIcc]
  linarith

/-! ### Main theorem -/

lemma exp_lower : (471500 : ℝ) ≤ exp 13.066 := by
  have e : (13.066 : ℝ) = ((13 : ℕ) : ℝ) * 1 + 0.066 := by norm_num
  rw [e, Real.exp_add, Real.exp_nat_mul]
  have h1 : (2.7182818283 : ℝ) ^ 13 ≤ exp 1 ^ 13 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 13
  have h2 : (0.066 : ℝ) + 1 ≤ exp 0.066 := Real.add_one_le_exp _
  have h3 : (2.7182818283 : ℝ) ^ 13 * 1.066 ≤ exp 1 ^ 13 * exp 0.066 := by
    apply mul_le_mul h1 (by linarith) (by norm_num) (by positivity)
  have h4 : (471500 : ℝ) ≤ (2.7182818283 : ℝ) ^ 13 * 1.066 := by norm_num
  linarith

lemma six_div_pi_sq : 6 / π ^ 2 ≤ 0.607928 := by
  have h := Real.pi_gt_d6
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem main (N : ℕ) (M : ℝ) (hM : exp 13.066 ≤ M) :
    ∑ t ∈ tBlock N M, |(moebius t : ℝ)| ≤ 0.6111 * M := by
  have hM0 : (471500 : ℝ) ≤ M := le_trans exp_lower hM
  have hMpos : 0 < M := by linarith
  set A := ⌊M⌋₊ with hA
  set B := ⌊2 * M⌋₊ with hB
  set D := Nat.sqrt B with hD
  have hAB : A ≤ B := Nat.floor_mono (by linarith)
  have hDDB : D * D ≤ B := Nat.sqrt_le B
  have hDD : (D : ℝ) * D ≤ 2 * M := by
    have : ((D * D : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hDDB
    have hB2 : (B : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
    push_cast at this; linarith
  have hD971 : 971 ≤ D := by
    rw [hD, Nat.le_sqrt]
    rw [hB, Nat.le_floor_iff (by linarith)]
    push_cast; linarith
  have hD1 : 1 ≤ D := by omega
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  -- Step 1: enlarge to the full dyadic block
  have hsub : tBlock N M ⊆ Ioc A B := by
    intro t ht
    simp only [tBlock, mem_filter, mem_Icc] at ht
    simp only [mem_Ioc]
    exact ⟨(Nat.floor_lt hMpos.le).mpr ht.2.1, (Nat.le_floor_iff (by linarith)).mpr ht.2.2⟩
  have h1 : ∑ t ∈ tBlock N M, |(moebius t : ℝ)| ≤ ∑ t ∈ Ioc A B, |(moebius t : ℝ)| :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  -- Step 2: Möbius expansion
  have h2 : ∑ t ∈ Ioc A B, |(moebius t : ℝ)| =
      ∑ t ∈ Ioc A B, ∑ d ∈ Icc 1 D, if d * d ∣ t then ((μ d : ℤ) : ℝ) else 0 := by
    apply sum_congr rfl
    intro t ht
    have ht0 : 0 < t := by simp only [mem_Ioc] at ht; omega
    have htB : t ≤ B := (mem_Ioc.mp ht).2
    rw [← sum_filter, ← Int.cast_abs, abs_moebius_eq_sum ht0, Int.cast_sum]
    apply sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, -⟩, hdd⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd ht0,
        Nat.le_sqrt.mpr (le_trans (Nat.le_of_dvd ht0 hdd) htB)⟩, hdd⟩
    · rintro ⟨-, hdd⟩
      exact ⟨⟨dvd_trans (dvd_mul_right d d) hdd, ht0.ne'⟩, hdd⟩
  -- Step 3: swap
  have h3 : ∑ t ∈ Ioc A B, ∑ d ∈ Icc 1 D, (if d * d ∣ t then ((μ d : ℤ) : ℝ) else 0) =
      ∑ d ∈ Icc 1 D, ((μ d : ℤ) : ℝ) * (((Ioc A B).filter (fun t => d * d ∣ t)).card : ℝ) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  -- Step 4: termwise bound
  have h4 : ∀ d ∈ Icc 1 D, ((μ d : ℤ) : ℝ) * (((Ioc A B).filter (fun t => d * d ∣ t)).card : ℝ)
      ≤ M * f d + 1 := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    rw [card_filter_dvd_Ioc hAB]
    have hk : (0 : ℝ) < ((d * d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hd1
    set y := M / ((d * d : ℕ) : ℝ) with hy
    have hy0 : 0 ≤ y := div_nonneg hMpos.le hk.le
    have eB : B / (d * d) = ⌊2 * y⌋₊ := by
      rw [hB, ← Nat.floor_div_natCast, hy, mul_div_assoc]
    have eA : A / (d * d) = ⌊y⌋₊ := by
      rw [hA, ← Nat.floor_div_natCast]
    have hle : A / (d * d) ≤ B / (d * d) := Nat.div_le_div_right hAB
    rw [Nat.cast_sub hle, eA, eB]
    have hfb := floor_diff_bound hy0
    have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast abs_moebius_le_one
    have hMf : M * f d = ((μ d : ℤ) : ℝ) * y := by
      rw [hy, f]; push_cast; field_simp
    rw [hMf]
    have : ((μ d : ℤ) : ℝ) * (((⌊2 * y⌋₊ : ℕ) : ℝ) - ((⌊y⌋₊ : ℕ) : ℝ) - y) ≤ 1 := by
      calc _ ≤ |((μ d : ℤ) : ℝ) * (((⌊2 * y⌋₊ : ℕ) : ℝ) - ((⌊y⌋₊ : ℕ) : ℝ) - y)| := le_abs_self _
        _ = |((μ d : ℤ) : ℝ)| * |((⌊2 * y⌋₊ : ℕ) : ℝ) - ((⌊y⌋₊ : ℕ) : ℝ) - y| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hmu hfb (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    nlinarith
  have h5 : ∑ d ∈ Icc 1 D, (M * f d + 1) = M * ∑ d ∈ Icc 1 D, f d + D := by
    rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    congr 1
  have h6 := partial_f_le D hD1
  have h7 := six_div_pi_sq
  -- final arithmetic
  have hfin : M * (6 / π ^ 2 + 1 / (D : ℝ)) + D ≤ 0.6111 * M := by
    have e : M * (6 / π ^ 2 + 1 / (D : ℝ)) + D = M * (6 / π ^ 2) + (M + D * D) / D := by
      field_simp; ring
    rw [e]
    have hq : (M + D * D) / D ≤ 3 * M / 971 := by
      rw [div_le_div_iff₀ hDpos (by norm_num)]
      have : (971 : ℝ) ≤ D := by exact_mod_cast hD971
      nlinarith
    nlinarith
  calc ∑ t ∈ tBlock N M, |(moebius t : ℝ)| ≤ ∑ t ∈ Ioc A B, |(moebius t : ℝ)| := h1
    _ = _ := h2
    _ = _ := h3
    _ ≤ ∑ d ∈ Icc 1 D, (M * f d + 1) := sum_le_sum h4
    _ = M * ∑ d ∈ Icc 1 D, f d + D := h5
    _ ≤ M * (6 / π ^ 2 + 1 / (D : ℝ)) + D := by nlinarith
    _ ≤ 0.6111 * M := hfin

end

end Sol_LL_Decomp1543a_sqf

open LL_Decomp1543a in
theorem solution (N : ℕ) (M : ℝ) (hM : exp 13.066 ≤ M) :
    ∑ t ∈ tBlock N M, |(moebius t : ℝ)| ≤ 0.6111 * M := Sol_LL_Decomp1543a_sqf.main N M hM
