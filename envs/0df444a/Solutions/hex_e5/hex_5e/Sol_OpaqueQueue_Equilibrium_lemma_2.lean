-- Prove2me | solution 1 for OpaqueQueue.Equilibrium.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:25:15.802357+00:00
-- url     : https://prove2.me/submissions/1cbab097-1b25-434a-abdb-558ad3842a0f

import Mathlib
import Definitions.hex_5b.hex_71.Def_OpaqueQueue_Equilibrium_Model

open OpaqueQueue.Equilibrium

namespace A_Opaque

variable (P : Params)

lemma E_pos (n : ℕ) : 0 < Real.exp (v P n / P.θ) := Real.exp_pos _

lemma den_pos (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 < 1 - q + q * Real.exp (v P n / P.θ) := by
  have hE := E_pos P n
  rcases eq_or_lt_of_le hq.2 with h | h
  · subst h; simpa using hE
  · have := mul_nonneg hq.1 hE.le; linarith

lemma jp_nonneg (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : 0 ≤ joinProb P q n := by
  unfold joinProb
  exact div_nonneg (mul_nonneg hq.1 (E_pos P n).le) (den_pos P q hq n).le

lemma jp_pos (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hq0 : 0 < q) (n : ℕ) : 0 < joinProb P q n := by
  unfold joinProb
  exact div_pos (mul_pos hq0 (E_pos P n)) (den_pos P q hq n)

lemma jp_lt (q₁ q₂ : ℝ) (h₁ : q₁ ∈ Set.Icc (0 : ℝ) 1) (h₂ : q₂ ∈ Set.Icc (0 : ℝ) 1)
    (h12 : q₁ < q₂) (n : ℕ) : joinProb P q₁ n < joinProb P q₂ n := by
  unfold joinProb
  have hE := E_pos P n
  rw [div_lt_div_iff₀ (den_pos P q₁ h₁ n) (den_pos P q₂ h₂ n)]
  have : 0 < (q₂ - q₁) * Real.exp (v P n / P.θ) := mul_pos (by linarith) hE
  nlinarith

lemma weight_zero (q : ℝ) : weight P q 0 = 1 := by simp [weight]

lemma weight_succ (q : ℝ) (n : ℕ) :
    weight P q (n + 1) = weight P q n * (rho P * joinProb P q n) := by
  unfold weight; rw [Finset.prod_range_succ, pow_succ]; ring

lemma weight_nonneg (hS : P.Standing) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ weight P q n := by
  have hρ : 0 < rho P := div_pos hS.1 hS.2.1
  induction n with
  | zero => rw [weight_zero]; exact zero_le_one
  | succ n ih => rw [weight_succ]; exact mul_nonneg ih (mul_nonneg hρ.le (jp_nonneg P q hq n))

lemma weight_pos (hS : P.Standing) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hq0 : 0 < q) (n : ℕ) :
    0 < weight P q n := by
  have hρ : 0 < rho P := div_pos hS.1 hS.2.1
  induction n with
  | zero => rw [weight_zero]; exact zero_lt_one
  | succ n ih => rw [weight_succ]; exact mul_pos ih (mul_pos hρ (jp_pos P q hq hq0 n))

lemma Z_pos (hS : P.Standing) (q : ℝ) (hq : Admissible P q) : 0 < ∑' k, weight P q k := by
  have := hq.2.le_tsum 0 (fun j _ => weight_nonneg P hS q hq.1 j)
  rw [weight_zero] at this; linarith

lemma stat_succ (q : ℝ) (n : ℕ) :
    stat P q (n + 1) = stat P q n * (rho P * joinProb P q n) := by
  unfold stat; rw [weight_succ]; ring

lemma stat_summable (q : ℝ) (hq : Admissible P q) : Summable (stat P q) := by
  unfold stat; exact hq.2.div_const _

lemma stat_tsum (hS : P.Standing) (q : ℝ) (hq : Admissible P q) : ∑' n, stat P q n = 1 := by
  unfold stat; rw [tsum_div_const]; exact div_self (Z_pos P hS q hq).ne'

lemma stat_nonneg (hS : P.Standing) (q : ℝ) (hq : Admissible P q) (n : ℕ) : 0 ≤ stat P q n :=
  div_nonneg (weight_nonneg P hS q hq.1 n) (Z_pos P hS q hq).le

lemma stat_pos (hS : P.Standing) (q : ℝ) (hq : Admissible P q) (hq0 : 0 < q) (n : ℕ) :
    0 < stat P q n :=
  div_pos (weight_pos P hS q hq.1 hq0 n) (Z_pos P hS q hq)

end A_Opaque

theorem solution (P : Params) (hS : P.Standing) (q₁ q₂ : ℝ) (h₁ : Admissible P q₁)
    (h₂ : Admissible P q₂) (h12 : q₁ < q₂) : ∃ n₀ : ℕ, 1 ≤ n₀ ∧
    (∀ n : ℕ, n < n₀ → stat P q₂ n - stat P q₁ n < 0) ∧
    (∀ n : ℕ, n₀ ≤ n → 0 ≤ stat P q₂ n - stat P q₁ n) ∧
    (∀ n : ℕ, n₀ < n → 0 < stat P q₂ n - stat P q₁ n) := by
  have hρ : 0 < rho P := div_pos hS.1 hS.2.1
  have hq2 : 0 < q₂ := lt_of_le_of_lt h₁.1.1 h12
  have s2pos := A_Opaque.stat_pos P hS q₂ h₂ hq2
  have sum1 := A_Opaque.stat_tsum P hS q₁ h₁
  have sum2 := A_Opaque.stat_tsum P hS q₂ h₂
  have sm1 := A_Opaque.stat_summable P q₁ h₁
  have sm2 := A_Opaque.stat_summable P q₂ h₂
  rcases eq_or_lt_of_le h₁.1.1 with hq1 | hq1
  · -- q₁ = 0: all mass at 0
    have hz : ∀ n, stat P q₁ (n + 1) = 0 := by
      intro n; rw [A_Opaque.stat_succ]
      simp [joinProb, ← hq1]
    have h0 : stat P q₁ 0 = 1 := by
      rw [← sum1, tsum_eq_single 0]
      intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact hz k
    have h20 : stat P q₂ 0 < 1 := by
      have := sm2.sum_le_tsum (Finset.range 2)
        (fun i _ => A_Opaque.stat_nonneg P hS q₂ h₂ i)
      rw [sum2, Finset.sum_range_succ, Finset.sum_range_one] at this
      have := s2pos 1
      linarith
    refine ⟨1, le_rfl, ?_, ?_, ?_⟩
    · intro n hn
      obtain rfl : n = 0 := by omega
      rw [h0]; linarith
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [hz]; linarith [s2pos (k + 1)]
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
      rw [show 1 + k + 1 = (1 + k) + 1 from rfl, hz]; linarith [s2pos (1 + k + 1)]
  · have s1pos := A_Opaque.stat_pos P hS q₁ h₁ hq1
    set r : ℕ → ℝ := fun n => stat P q₂ n / stat P q₁ n with hr
    have rsucc : ∀ n, r n < r (n + 1) := by
      intro n
      simp only [hr]
      rw [A_Opaque.stat_succ, A_Opaque.stat_succ]
      have hp1 := A_Opaque.jp_pos P q₁ h₁.1 hq1 n
      have hlt := A_Opaque.jp_lt P q₁ q₂ h₁.1 h₂.1 h12 n
      rw [div_lt_div_iff₀ (s1pos n) (mul_pos (s1pos n) (mul_pos hρ hp1))]
      have := s2pos n
      have := s1pos n
      have : 0 < stat P q₂ n * stat P q₁ n * rho P := by positivity
      nlinarith
    have rmono : StrictMono r := strictMono_nat_of_lt_succ rsucc
    have key : ∀ n, r n < 1 ↔ stat P q₂ n < stat P q₁ n := fun n => div_lt_one (s1pos n)
    have key' : ∀ n, 1 ≤ r n ↔ stat P q₁ n ≤ stat P q₂ n := fun n => one_le_div (s1pos n)
    have hex : ∃ n, 1 ≤ r n := by
      by_contra h
      push Not at h
      have := sm2.tsum_lt_tsum (f := stat P q₂) (g := stat P q₁) (i := 0)
        (fun n => ((key n).1 (h n)).le) ((key 0).1 (h 0)) sm1
      linarith
    classical
    set n₀ := Nat.find hex with hn₀
    have hspec : 1 ≤ r n₀ := Nat.find_spec hex
    have hpos : 1 ≤ n₀ := by
      by_contra h0
      have h0' : n₀ = 0 := by omega
      rw [h0'] at hspec
      have hge : ∀ n, stat P q₁ n ≤ stat P q₂ n := by
        intro n
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; exact (key' 0).1 hspec
        · exact (key' n).1 (hspec.trans (rmono h).le)
      have hgt : stat P q₁ 1 < stat P q₂ 1 := by
        have := rmono (show 0 < 1 by norm_num)
        have h1r : 1 < r 1 := lt_of_le_of_lt hspec this
        simp only [hr] at h1r
        rwa [one_lt_div (s1pos 1)] at h1r
      have := sm1.tsum_lt_tsum hge hgt sm2
      linarith
    refine ⟨n₀, hpos, ?_, ?_, ?_⟩
    · intro n hn
      have : ¬ 1 ≤ r n := Nat.find_min hex hn
      have := (key n).1 (by linarith)
      linarith
    · intro n hn
      have : 1 ≤ r n := hspec.trans (rmono.monotone hn)
      have := (key' n).1 this
      linarith
    · intro n hn
      have h1r : 1 < r n := lt_of_le_of_lt hspec (rmono hn)
      simp only [hr] at h1r
      rw [one_lt_div (s1pos n)] at h1r
      linarith
