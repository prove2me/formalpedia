-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.greedyContactInterlacing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:56:19.605694+00:00
-- url     : https://prove2.me/submissions/a387f85a-8e54-4be5-80bd-7f3f594f12ce

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic
open scoped NNReal
set_option autoImplicit false

theorem solution
    (R : WithTop NNReal → WithTop NNReal) (hR : Monotone R)
    (x y : Nat → WithTop NNReal)
    (hx : ∀ n, x (n+1) = R (x n))
    (hy : ∀ n, y (n+1) = R (y n))
    (h₀ : x 0 ≤ y 0) (h₁ : y 0 ≤ x 1)
    (f : WithTop NNReal → Real) (hf : Antitone f)
    (hn : ∀ t, 0 ≤ f t) (N : Nat) :
    (∀ n, x n ≤ y n ∧ y n ≤ x (n+1)) ∧
    0 ≤ (∑ i ∈ Finset.range N, f (x i)) - (∑ i ∈ Finset.range N, f (y i)) ∧
    (∑ i ∈ Finset.range N, f (x i)) - (∑ i ∈ Finset.range N, f (y i)) ≤ f (x 0) := by
  have H (n : Nat) : x n ≤ y n ∧ y n ≤ x (n+1) := by
    induction n with
    | zero => exact ⟨h₀,h₁⟩
    | succ n ih =>
      constructor
      · rw [hx n,hy n]
        exact hR ih.1
      · rw [hy n,hx (n+1)]
        exact hR ih.2
  have hlow : (∑ i ∈ Finset.range N, f (y i)) ≤
      ∑ i ∈ Finset.range N, f (x i) :=
    Finset.sum_le_sum fun i _ => hf (H i).1
  have htel (n : Nat) : (∑ i ∈ Finset.range n, f (x i)) -
      (∑ i ∈ Finset.range n, f (y i)) ≤ f (x 0) - f (x n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have hi := hf (H n).2
      linarith
  exact ⟨H,sub_nonneg.mpr hlow,(htel N).trans (sub_le_self _ (hn _))⟩
