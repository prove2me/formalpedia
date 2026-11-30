-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Greedy.source_tails_light
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:43:01.142147+00:00
-- url     : https://prove2.me/submissions/ee630b37-0cbc-429d-9881-8d246a1a206d

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V : Type} [DecidableEq V] (C : Finset V) (part : V → Finset V)
    (w : V → Finset V → ℝ) (τ : ℝ)
    -- C is a source of the condensation: no part A ≠ C has a quotient edge A → C,
    -- where A → C means some u ∈ A sends more than τ into C
    (hsource : ∀ u : V, part u ≠ C → ¬ τ < w u C) :
    -- every external tail (a vertex outside C, whose part differs from C) sends at most τ into C
    (∀ u : V, part u ≠ C → w u C ≤ τ) ∧
    -- if the external tails T carry total weight f(C) ≥ L > 0 with τ = L/(4d), there are
    -- at least 4d tails, so the sorted list has at least one full group of d tails
    (∀ (T : Finset V) (L : ℝ) (d : ℕ), 1 ≤ d → 0 < L → τ = L / (4 * d) →
      (∀ u ∈ T, part u ≠ C) → L ≤ T.sum (fun u => w u C) →
      4 * d ≤ T.card ∧ 1 ≤ T.card / d) := by
  have light : ∀ u : V, part u ≠ C → w u C ≤ τ := fun u hu => not_lt.mp (hsource u hu)
  refine ⟨light, fun T L d hd hL hτ hT hsum => ?_⟩
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hτpos : 0 < τ := by rw [hτ]; positivity
  have hbound : T.sum (fun u => w u C) ≤ T.card * τ := by
    calc T.sum (fun u => w u C) ≤ T.sum (fun _ => τ) := sum_le_sum fun u hu => light u (hT u hu)
      _ = T.card * τ := by rw [sum_const, nsmul_eq_mul]
  have h4 : ((4 * d : ℕ) : ℝ) ≤ T.card := by
    have : L ≤ T.card * (L / (4 * d)) := by rw [← hτ]; linarith
    rw [mul_div_assoc', le_div_iff₀ (by positivity)] at this
    push_cast
    nlinarith
  have h4n : 4 * d ≤ T.card := by exact_mod_cast h4
  refine ⟨h4n, ?_⟩
  rw [Nat.one_le_div_iff (by omega)]
  omega
