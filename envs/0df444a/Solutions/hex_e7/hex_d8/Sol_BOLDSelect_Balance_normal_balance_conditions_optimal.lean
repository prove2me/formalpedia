-- Prove2me | solution 1 for BOLDSelect.Balance.normal_balance_conditions_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T03:28:50.069199+00:00
-- url     : https://prove2.me/submissions/d649700e-b7c3-4311-bae2-d23436cb6429

import Mathlib

open Finset

namespace BOLDSelect.Balance

lemma opt_cs (p q P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) :
    (p + q) ^ 2 / (P + Q) ≤ p ^ 2 / P + q ^ 2 / Q := by
  rw [div_le_iff₀ (by positivity)]
  have e : (p ^ 2 / P + q ^ 2 / Q) * (P + Q) - (p + q) ^ 2 = (p * Q - q * P) ^ 2 / (P * Q) := by
    field_simp; ring
  have : 0 ≤ (p * Q - q * P) ^ 2 / (P * Q) := by positivity
  linarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (μ s α : Fin M → ℝ) (xstar : Fin M)
    (hs : ∀ x, 0 < s x) (hμ : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (h7 : α xstar ^ 2 / s xstar = ∑ x ∈ univ.erase xstar, α x ^ 2 / s x)
    (h8 : ∀ x y, x ≠ xstar → y ≠ xstar →
      (μ x - μ xstar) ^ 2 / (s xstar / α xstar + s x / α x) =
      (μ y - μ xstar) ^ 2 / (s xstar / α xstar + s y / α y))
    (β : Fin M → ℝ) (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1) (x : Fin M) (hx : x ≠ xstar) :
    ∃ y, y ≠ xstar ∧
      (μ y - μ xstar) ^ 2 / (2 * (s xstar / β xstar + s y / β y)) ≤
      (μ x - μ xstar) ^ 2 / (2 * (s xstar / α xstar + s x / α x)) := by
  set S := univ.erase xstar with hS
  set a := α xstar
  set a' := β xstar
  have ha := hα xstar
  have ha' := hβ xstar
  have hss := hs xstar
  set p := s xstar / a with hp
  set P := s xstar / a' with hP
  have hp0 : 0 < p := by positivity
  have hP0 : 0 < P := by positivity
  set t := (μ x - μ xstar) ^ 2 / (p + s x / α x) with ht
  have hd : ∀ y, y ≠ xstar → 0 < (μ y - μ xstar) ^ 2 := fun y hy => by
    have := hμ y hy; nlinarith
  -- weights
  set w : Fin M → ℝ := fun y => α y ^ 2 / s y * (p + s y / α y) ^ 2 / (μ y - μ xstar) ^ 2 with hw
  have hwpos : ∀ y ∈ S, 0 < w y := fun y hy => by
    have hy' : y ≠ xstar := ne_of_mem_erase hy
    have := hα y; have := hs y; have := hd y hy'
    simp only [hw]; positivity
  -- value at α
  have hwα : ∀ y ∈ S, w y * t = α y ^ 2 / s y * p + α y := fun y hy => by
    have hy' : y ≠ xstar := ne_of_mem_erase hy
    have hty : t = (μ y - μ xstar) ^ 2 / (p + s y / α y) := h8 x y hx hy'
    rw [hty]
    have := hα y; have := hs y; have := hd y hy'
    have hq : 0 < p + s y / α y := by positivity
    simp only [hw]
    have h1 : μ y - μ xstar ≠ 0 := sub_ne_zero.2 (ne_of_lt (hμ y hy'))
    have h2 : p + s y / α y ≠ 0 := hq.ne'
    have h3 : s y ≠ 0 := (hs y).ne'
    have h4 : α y ≠ 0 := (hα y).ne'
    field_simp
  -- bound at β
  have hwβ : ∀ y ∈ S, w y * ((μ y - μ xstar) ^ 2 / (P + s y / β y)) ≤
      α y ^ 2 / s y * (s xstar * a' / a ^ 2) + β y := fun y hy => by
    have hy' : y ≠ xstar := ne_of_mem_erase hy
    have hay := hα y; have hsy := hs y; have hdy := hd y hy'; have hby := hβ y
    have hcs := opt_cs p (s y / α y) P (s y / β y) hP0 (by positivity)
    have e1 : w y * ((μ y - μ xstar) ^ 2 / (P + s y / β y)) =
        α y ^ 2 / s y * ((p + s y / α y) ^ 2 / (P + s y / β y)) := by
      have h1 : μ y - μ xstar ≠ 0 := sub_ne_zero.2 (ne_of_lt (hμ y hy'))
      have : P + s y / β y ≠ 0 := by positivity
      simp only [hw]; field_simp
    have e2 : α y ^ 2 / s y * (p ^ 2 / P + (s y / α y) ^ 2 / (s y / β y)) =
        α y ^ 2 / s y * (s xstar * a' / a ^ 2) + β y := by
      rw [hp, hP]; field_simp
    rw [e1, ← e2]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hsumα : ∑ y ∈ S, w y * t = 1 := by
    rw [sum_congr rfl hwα, sum_add_distrib, ← sum_mul, ← h7]
    have : a ^ 2 / s xstar * p = a := by rw [hp]; field_simp
    rw [this, ← hα1, ← add_sum_erase univ α (mem_univ xstar)]
  have hsumβ : ∑ y ∈ S, w y * ((μ y - μ xstar) ^ 2 / (P + s y / β y)) ≤ 1 := by
    refine (sum_le_sum hwβ).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← sum_mul, ← h7]
    have : a ^ 2 / s xstar * (s xstar * a' / a ^ 2) = a' := by
      have ha0 : a ≠ 0 := ha.ne'
      have hs0 : s xstar ≠ 0 := hss.ne'
      field_simp
    rw [this, ← hβ1, ← add_sum_erase univ β (mem_univ xstar)]
  by_contra hcon
  push Not at hcon
  have hlt : ∑ y ∈ S, w y * t < ∑ y ∈ S, w y * ((μ y - μ xstar) ^ 2 / (P + s y / β y)) := by
    apply sum_lt_sum_of_nonempty ⟨x, mem_erase.2 ⟨hx, mem_univ x⟩⟩
    intro y hy
    have hy' : y ≠ xstar := ne_of_mem_erase hy
    apply mul_lt_mul_of_pos_left _ (hwpos y hy)
    have := hcon y hy'
    rw [mul_comm 2 _, ← div_div, mul_comm 2 _, ← div_div] at this
    have h2 := (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).1 this
    exact h2
  linarith


