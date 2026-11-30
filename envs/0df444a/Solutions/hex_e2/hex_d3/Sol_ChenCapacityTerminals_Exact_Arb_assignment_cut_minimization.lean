-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.assignment_cut_minimization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:49:16.773008+00:00
-- url     : https://prove2.me/submissions/fa5fe977-9586-4153-a6d0-a1f38da06855

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [DecidableEq V] [DecidableEq E] (edges : Finset E)
    (p₁ p₂ : E → V) (c : E → ℝ) (hc : ∀ e ∈ edges, 0 ≤ c e) (K q : ℝ)
    (hK : ∀ e ∈ edges, c e ≤ K) (U : Finset V) :
    -- cut value of the source side {s} ∪ U ∪ W in the assignment network
    let cut : Finset E → ℝ := fun W =>
      (edges.sum fun e => if e ∈ W then 0 else c e) +
      (edges.sum fun e => if e ∈ W then
          ((if p₁ e ∈ U then 0 else K) + (if p₂ e ∈ U then 0 else K)) else 0) +
      q * U.card
    let Wstar : Finset E := edges.filter fun e => p₁ e ∈ U ∧ p₂ e ∈ U
    cut Wstar = (edges.sum c) - (edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) +
        q * U.card ∧
    (∀ W : Finset E, cut Wstar ≤ cut W) ∧
    (∀ W : Finset E, cut W < edges.sum c →
      q * U.card < edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) := by
  intro cut Wstar
  have hstar : cut Wstar =
      (edges.sum c) - (edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0) +
        q * U.card := by
    simp only [cut, Wstar]
    have h1 : (edges.sum fun e => if e ∈ edges.filter (fun e => p₁ e ∈ U ∧ p₂ e ∈ U)
        then (0 : ℝ) else c e) =
        edges.sum c - edges.sum fun e => if p₁ e ∈ U ∧ p₂ e ∈ U then c e else 0 := by
      rw [eq_sub_iff_add_eq, ← sum_add_distrib]
      apply sum_congr rfl
      intro e he
      simp only [mem_filter]
      by_cases h : p₁ e ∈ U ∧ p₂ e ∈ U <;> simp [h, he]
    have h2 : (edges.sum fun e => if e ∈ edges.filter (fun e => p₁ e ∈ U ∧ p₂ e ∈ U) then
        ((if p₁ e ∈ U then (0 : ℝ) else K) + (if p₂ e ∈ U then 0 else K)) else 0) = 0 := by
      apply sum_eq_zero
      intro e he
      simp only [mem_filter]
      by_cases h : p₁ e ∈ U ∧ p₂ e ∈ U
      · simp [h.1, h.2]
      · simp [h]
    rw [h1, h2]; ring
  have hmin : ∀ W : Finset E, cut Wstar ≤ cut W := by
    intro W
    simp only [cut, Wstar]
    have : ∀ e ∈ edges,
        (if e ∈ edges.filter (fun e => p₁ e ∈ U ∧ p₂ e ∈ U) then (0 : ℝ) else c e) +
          (if e ∈ edges.filter (fun e => p₁ e ∈ U ∧ p₂ e ∈ U) then
            ((if p₁ e ∈ U then (0 : ℝ) else K) + (if p₂ e ∈ U then 0 else K)) else 0) ≤
        (if e ∈ W then (0 : ℝ) else c e) +
          (if e ∈ W then ((if p₁ e ∈ U then (0 : ℝ) else K) + (if p₂ e ∈ U then 0 else K))
            else 0) := by
      intro e he
      have h0 := hc e he
      have hk := hK e he
      simp only [mem_filter]
      by_cases hw : e ∈ W <;> by_cases a1 : p₁ e ∈ U <;> by_cases a2 : p₂ e ∈ U <;>
        simp [hw, a1, a2, he, h0] <;> linarith
    have := sum_le_sum this
    rw [sum_add_distrib, sum_add_distrib] at this
    linarith
  refine ⟨hstar, hmin, fun W hW => ?_⟩
  have := hmin W
  rw [hstar] at this
  linarith
