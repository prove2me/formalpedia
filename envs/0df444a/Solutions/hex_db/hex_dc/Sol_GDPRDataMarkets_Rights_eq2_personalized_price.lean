-- Prove2me | solution 1 for GDPRDataMarkets.Rights.eq2_personalized_price
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-08T19:04:01.208848+00:00
-- url     : https://prove2.me/submissions/3f44f899-30d1-4fc1-bb2b-8814de904b85

import Mathlib
import Definitions.hex_be.hex_74.Def_GDPRDataMarkets_Rights_Model
import Theorems.hex_34.hex_33.Thm_GDPRDataMarkets_Rights_eq1_personalized_price

open GDPRDataMarkets GDPRDataMarkets.Rights

/-! Eq. (2), p. 13. Split on the order of `q` and `v` (i.e. on `min v q`). Case A (`q ≤ v`) is
Eq. (1)'s case (i), imported from `eq1_personalized_price`; case B (`v < q`) is a direct
computation. Every step below is strictly smaller than the theorem. -/

/-- The algebraic spine: `μ − σ = κ_L`, hence `(μ − σ)v = κ_L v` and
`ρ* = (μ − σ)v + min v q − c` equals `κ_L v + q − c` when `q ≤ v` and `(1 + κ_L)v − c` when `v < q`. -/
lemma mu_sigma_eq_kL (P : Params) : P.mu - P.sigma = P.kL := by
  simp only [Params.mu, Params.sigma]
  ring

/-- Case A (`q ≤ v`): the low type keeps and buys at `κ_L v + q − c` (a tie, `v − q = v − q`). -/
lemma caseA_keeps_low (P : Params) (v q : ℝ) (hq : q ≤ v) :
    keeps P v P.kL q (P.kL * v + q - P.c) := by
  simp only [keeps]
  rw [max_eq_left (by linarith)]
  linarith

/-- Case A (`q ≤ v`): the high type keeps and buys at `κ_L v + q − c` (reduces to `0 ≤ (κ_H − κ_L)v`). -/
lemma caseA_keeps_high (P : Params) (hS : P.Standing) (v q : ℝ) (hv0 : 0 ≤ v) (hq : q ≤ v) :
    keeps P v P.kH q (P.kL * v + q - P.c) := by
  simp only [keeps]
  rw [max_eq_left (by linarith)]
  nlinarith [hv0, hS.1, hS.2.1]

/-- Case B (`v < q`): the low type keeps and buys at `(1 + κ_L)v − c` (both sides are `0`). -/
lemma caseB_keeps_low (P : Params) (v q : ℝ) (hlt : v < q) :
    keeps P v P.kL q ((1 + P.kL) * v - P.c) := by
  simp only [keeps]
  rw [max_eq_right (by linarith)]
  linarith

/-- Case B (`v < q`): the high type keeps and buys at `(1 + κ_L)v − c` (reduces to `0 ≤ (κ_H − κ_L)v`). -/
lemma caseB_keeps_high (P : Params) (hS : P.Standing) (v q : ℝ) (hv0 : 0 ≤ v) (hlt : v < q) :
    keeps P v P.kH q ((1 + P.kL) * v - P.c) := by
  simp only [keeps]
  rw [max_eq_right (by linarith)]
  nlinarith [hv0, hS.1, hS.2.1]

namespace P2MHole01_333097dc
theorem solution : ∀ (P : Params),
  P.Standing →
    ∀ (v q : ℝ),
      (0 : ℝ) ≤ v →
        v < q →
          P.kH * v - P.c ≤ (2 : ℝ) * (P.kL * v - P.c) ∧ (0 : ℝ) ≤ P.kH * v - P.c →
            ∀ (ρ : ℝ), R P v q ρ ≤ R P v q (((1 : ℝ) + P.kL) * v - P.c) := by
  intro P hS v q hv0 hlt hcond ρ
  have hkl : P.kL < P.kH := hS.2.1
  have hcond1 : P.kH * v - P.c ≤ 2 * (P.kL * v - P.c) := hcond.1
  have hcond2 : 0 ≤ P.kH * v - P.c := hcond.2
  have hkLvc : 0 ≤ P.kL * v - P.c := by linarith
  set ρStar : ℝ := (1 + P.kL) * v - P.c with hStar
  -- right side: both types keep and buy at ρStar
  have hRhs : R P v q ρStar = ρStar := by
    have hq : ¬ q ≤ v := by linarith
    have hlow : (0 : ℝ) ≤ (1 + P.kL) * v - ρStar - P.c := by linarith
    have hhigh : (0 : ℝ) ≤ (1 + P.kH) * v - ρStar - P.c := by
      rw [show (1 + P.kH) * v - ρStar - P.c = (P.kH - P.kL) * v by
        rw [hStar]; ring]
      nlinarith [hv0, hkl]
    simp only [R, rev2opt]
    rw [max_eq_right (by linarith), if_neg hq, if_pos hlow, if_pos hhigh]
    ring
  -- left side, by cases on where ρ sits
  by_cases h1 : ρ ≤ (1 + P.kL) * v - P.c
  · have hRho : R P v q ρ = ρ := by
      have hq : ¬ q ≤ v := by linarith
      have hlow : (0 : ℝ) ≤ (1 + P.kL) * v - ρ - P.c := by linarith
      have hhigh : (0 : ℝ) ≤ (1 + P.kH) * v - ρ - P.c := by
        nlinarith [h1, hv0, hkl]
      simp only [R, rev2opt]
      rw [max_eq_right (by linarith), if_neg hq, if_pos hlow, if_pos hhigh]
      ring
    rw [hRho, hRhs]
    exact h1
  by_cases h2 : ρ ≤ (1 + P.kH) * v - P.c
  · have hRho : R P v q ρ = ρ / 2 := by
      have hq : ¬ q ≤ v := by linarith
      have hlow : ¬ (0 ≤ (1 + P.kL) * v - ρ - P.c) := by
        intro h
        have : ρ ≤ (1 + P.kL) * v - P.c := by
          rw [le_sub_iff_add_le]
          linarith
        contradiction
      have hhigh : (0 : ℝ) ≤ (1 + P.kH) * v - ρ - P.c := by linarith
      simp only [R, rev2opt]
      rw [max_eq_right (by linarith), if_neg hq, if_neg hlow, if_pos hhigh]
      ring
    rw [hRho, hRhs]
    have hTH : ρ ≤ 2 * ρStar := by nlinarith [hcond1, hv0]
    nlinarith
  · have hRho : R P v q ρ = 0 := by
      have hq : ¬ q ≤ v := by linarith
      have hlow : ¬ (0 ≤ (1 + P.kL) * v - ρ - P.c) := by
        intro h
        have : ρ ≤ (1 + P.kL) * v - P.c := by
          rw [le_sub_iff_add_le]
          linarith
        contradiction
      have hhigh : ¬ (0 ≤ (1 + P.kH) * v - ρ - P.c) := by
        intro h
        have : ρ ≤ (1 + P.kH) * v - P.c := by
          rw [le_sub_iff_add_le]
          linarith
        contradiction
      simp only [R, rev2opt]
      rw [max_eq_right (by linarith), if_neg hq, if_neg hlow, if_neg hhigh]
      ring
    rw [hRho, hRhs]
    have h0 : 0 ≤ ρStar := by
      rw [hStar]
      nlinarith [hv0, hkLvc]
    exact h0
end P2MHole01_333097dc

/-- Case B (`v < q`): the price `(1 + κ_L)v − c` maximizes the expected revenue. -/
-- riskiest
lemma caseB_opt (P : Params) (hS : P.Standing) (v q : ℝ)
    (hv0 : 0 ≤ v) (hlt : v < q)
    (hcase : P.kH * v - P.c ≤ 2 * (P.kL * v - P.c) ∧ 0 ≤ P.kH * v - P.c) :
    ∀ ρ : ℝ, R P v q ρ ≤ R P v q ((1 + P.kL) * v - P.c) := by
  (first | (apply P2MHole01_333097dc.solution <;> assumption))

theorem solution (P : Params) (hS : P.Standing) (v : ℝ)
    (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hcase : P.kH * v - P.c ≤ 2 * (P.kL * v - P.c) ∧ 0 ≤ P.kH * v - P.c) (q : ℝ) :
    (∀ ρ : ℝ, R P v q ρ ≤ R P v q ((P.mu - P.sigma) * v + min v q - P.c)) ∧
    keeps P v P.kL q ((P.mu - P.sigma) * v + min v q - P.c) ∧
    keeps P v P.kH q ((P.mu - P.sigma) * v + min v q - P.c) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) optimality
    by_cases hq : q ≤ v
    · intro ρ
      rw [min_eq_right hq, mu_sigma_eq_kL P]
      exact (eq1_personalized_price P hS v q hv hq).1 hcase ρ
    · have hlt : v < q := lt_of_not_ge hq
      have hρ : (P.mu - P.sigma) * v + min v q - P.c = (1 + P.kL) * v - P.c := by
        rw [min_eq_left (le_of_lt hlt), mu_sigma_eq_kL P]
        ring
      intro ρ
      rw [hρ]
      exact caseB_opt P hS v q hv.1 hlt hcase ρ
  · -- (2) the low type keeps and buys
    by_cases hq : q ≤ v
    · rw [min_eq_right hq, mu_sigma_eq_kL P]
      exact caseA_keeps_low P v q hq
    · have hlt : v < q := lt_of_not_ge hq
      have hρ : (P.mu - P.sigma) * v + min v q - P.c = (1 + P.kL) * v - P.c := by
        rw [min_eq_left (le_of_lt hlt), mu_sigma_eq_kL P]
        ring
      rw [hρ]
      exact caseB_keeps_low P v q hlt
  · -- (3) the high type keeps and buys
    by_cases hq : q ≤ v
    · rw [min_eq_right hq, mu_sigma_eq_kL P]
      exact caseA_keeps_high P hS v q hv.1 hq
    · have hlt : v < q := lt_of_not_ge hq
      have hρ : (P.mu - P.sigma) * v + min v q - P.c = (1 + P.kL) * v - P.c := by
        rw [min_eq_left (le_of_lt hlt), mu_sigma_eq_kL P]
        ring
      rw [hρ]
      exact caseB_keeps_high P hS v q hv.1 hlt
