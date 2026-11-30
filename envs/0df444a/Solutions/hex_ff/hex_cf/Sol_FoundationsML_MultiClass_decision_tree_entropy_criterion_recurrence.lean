-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_entropy_criterion_recurrence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:39:16.695159+00:00
-- url     : https://prove2.me/submissions/cfca5673-a810-4f8b-8cf1-916abee12161

import Mathlib
import Theorems.hex_89.hex_d8.Thm_FoundationsML_MultiClass_decision_tree_sqrt_criterion_recurrence

open FoundationsML.MultiClass

theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (G : ℕ → ℝ)
    (hG0 : ∀ t, 0 ≤ G t) (hG1 : G 1 ≤ 1)
    (hrec : ∀ t : ℕ, 1 ≤ t →
      G (t + 1) ≤ G t - γ ^ 2 * G t / (4 * t * Real.logb 2 (4 / G t))) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t →
      (1 / ε) ^ (4 * Real.logb 2 (4 / ε) / γ ^ 2) ≤ (t : ℝ) → G t ≤ ε := by
  have hγ2 : 0 < γ ^ 2 := by positivity
  have hγ2le : γ ^ 2 ≤ 1 := by nlinarith
  -- the decrement is nonnegative whenever 0 ≤ G s ≤ 4
  have hdec : ∀ s : ℕ, G s ≤ 4 → 0 ≤ γ ^ 2 * G s / (4 * s * Real.logb 2 (4 / G s)) := by
    intro s hs
    apply div_nonneg (mul_nonneg hγ2.le (hG0 s))
    apply mul_nonneg (by positivity)
    rcases (hG0 s).lt_or_eq with h | h
    · apply Real.logb_nonneg (by norm_num)
      rw [le_div_iff₀ h]; linarith
    · rw [← h]; simp
  -- G is bounded by 1 and nonincreasing from index 1 on
  have hle1 : ∀ n : ℕ, 1 ≤ n → G n ≤ 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hG1
    | succ n hn ih =>
      have := hrec n hn
      have := hdec n (by linarith)
      linarith
  have hmono : ∀ s : ℕ, 1 ≤ s → G (s + 1) ≤ G s := by
    intro s hs
    have := hrec s hs
    have := hdec s (by linarith [hle1 s hs])
    linarith
  have hanti : ∀ a b : ℕ, 1 ≤ a → a ≤ b → G b ≤ G a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact le_trans (hmono n (le_trans ha hn)) ih
  intro ε hε0 hε1 t ht htbig
  by_contra hcon
  push Not at hcon
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Λ = log₂(4/ε) ≥ 2
  set Λ : ℝ := Real.logb 2 (4 / ε) with hΛ
  have hΛ2 : 2 ≤ Λ := by
    rw [hΛ, Real.logb, le_div_iff₀ hL]
    have h1 : Real.log 4 ≤ Real.log (4 / ε) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hΛ0 : 0 < Λ := by linarith
  set γ' : ℝ := γ / Real.sqrt Λ with hγ'
  have hγ'sq : γ' ^ 2 = γ ^ 2 / Λ := by
    rw [hγ', div_pow, Real.sq_sqrt hΛ0.le]
  have hγ'0 : 0 < γ' := by rw [hγ']; positivity
  have hγ'sqle : γ' ^ 2 ≤ 1 := by
    rw [hγ'sq, div_le_one hΛ0]; linarith
  have hγ'1 : γ' ≤ 1 := by nlinarith
  set G' : ℕ → ℝ := fun s => if s ≤ t then G s else 0 with hG'
  have hG'0 : ∀ s, 0 ≤ G' s := by
    intro s; simp only [hG']; split_ifs
    · exact hG0 s
    · exact le_rfl
  have hG'1 : G' 1 ≤ 1 := by
    show (if 1 ≤ t then G 1 else 0) ≤ 1
    rw [if_pos ht]; exact hG1
  have hrec' : ∀ s : ℕ, 1 ≤ s → ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
      G' (s + 1) ≤ G' s - (γ' ^ 2 * (1 - 2 * q) ^ 2 * G' s / (4 * s) +
        γ' ^ 2 * (q * (1 - q)) * G' s / s) := by
    intro s hs
    refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    have hspos : (0:ℝ) < s := by exact_mod_cast hs
    have e : G' s - (γ' ^ 2 * (1 - 2 * (1 / 2 : ℝ)) ^ 2 * G' s / (4 * s) +
        γ' ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2)) * G' s / s) = (1 - γ' ^ 2 / (4 * s)) * G' s := by
      field_simp; ring
    rw [e]
    by_cases hst : s + 1 ≤ t
    · have hs' : s ≤ t := by omega
      have e1 : G' (s + 1) = G (s + 1) := by simp [hG', hst]
      have e2 : G' s = G s := by simp [hG', hs']
      rw [e1, e2]
      have hGs : ε < G s := lt_of_lt_of_le hcon (hanti s t hs hs')
      have hGs0 : 0 < G s := lt_trans hε0 hGs
      have hGs1 : G s ≤ 1 := hle1 s hs
      have hℓpos : 0 < Real.logb 2 (4 / G s) := by
        apply Real.logb_pos (by norm_num)
        rw [lt_div_iff₀ hGs0]; linarith
      have hℓle : Real.logb 2 (4 / G s) ≤ Λ := by
        rw [hΛ]
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) hε0 hGs.le
      have hcmp : γ ^ 2 * G s / (4 * s * Λ) ≤ γ ^ 2 * G s / (4 * s * Real.logb 2 (4 / G s)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hℓle (by positivity))
      have e3 : (1 - γ' ^ 2 / (4 * s)) * G s = G s - γ ^ 2 * G s / (4 * s * Λ) := by
        rw [hγ'sq]; field_simp
      rw [e3]
      have := hrec s hs
      linarith
    · have e1 : G' (s + 1) = 0 := by simp [hG', hst]
      rw [e1]
      apply mul_nonneg _ (hG'0 s)
      have : γ' ^ 2 / (4 * s) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have : (1:ℝ) ≤ s := by exact_mod_cast hs
        linarith
      linarith
  have h := (decision_tree_sqrt_criterion_recurrence γ' hγ'0 hγ'1 G' hG'0 hG'1 hrec').2.2.1
    ε hε0 hε1 t ht (by
      have : 4 / γ' ^ 2 = 4 * Λ / γ ^ 2 := by rw [hγ'sq]; field_simp
      rw [this]; exact htbig)
  have e : G' t = G t := by simp [hG']
  rw [e] at h
  linarith
