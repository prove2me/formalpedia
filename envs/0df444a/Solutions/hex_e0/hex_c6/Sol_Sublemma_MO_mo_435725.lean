-- Prove2me | solution 1 for Sublemma.MO.mo_435725
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:57:34.272696+00:00
-- url     : https://prove2.me/submissions/8aa9c7c3-d135-4df4-9f34-192ef27be6f6

import Mathlib
import Mathlib.Tactic

set_option autoImplicit false

open Finset

-- Problem: Traveling salesperson problem algorithm (MO 435725)
-- Any tour of length at most U must avoid both the edge u→v and v→u:
-- keeping that edge forces total length ≥ 2∑p + (D u v − p u − p v) > U.

theorem solution : ∀ {V : Type} [Fintype V] (D : V → V → ℝ) (hD : ∀ x y, D x y = D y x) (p : V → ℝ) (hp : ∀ x y, p x + p y ≤ D x y) (U : ℝ) (u v : V) (hgap : U - 2 * (∑ x, p x) < D u v - p u - p v),
    ∀ σ : Equiv.Perm V, (∑ x, D x (σ x)) ≤ U → σ u ≠ v ∧ σ v ≠ u := by
  intro V _ D hD p hp U u v hgap σ hlen
  have hcomp : ∑ x, p (σ x) = ∑ x, p x := Equiv.sum_comp σ p
  have key : ∀ a b : V, D a b = D u v → p a + p b = p u + p v → σ a = b →
      U < ∑ x, D x (σ x) := by
    intro a b hDab hpsum hab
    haveI := Classical.decEq V
    have hs0 : ∑ x ∈ univ.erase a, D x (σ x) + D a (σ a) = ∑ x, D x (σ x) :=
      Finset.sum_erase_add _ _ (mem_univ a)
    rw [hab] at hs0
    have hs1 : ∑ x ∈ univ.erase a, p x + p a = ∑ x, p x :=
      Finset.sum_erase_add _ _ (mem_univ a)
    have hs2 : ∑ x ∈ univ.erase a, p (σ x) + p (σ a) = ∑ x, p (σ x) :=
      Finset.sum_erase_add _ _ (mem_univ a)
    rw [hab] at hs2
    have hsplitA : ∑ x ∈ univ.erase a, (p x + p (σ x)) =
        (∑ x ∈ univ.erase a, p x) + (∑ x ∈ univ.erase a, p (σ x)) :=
      Finset.sum_add_distrib
    have hbound : ∑ x ∈ univ.erase a, (p x + p (σ x)) ≤ ∑ x ∈ univ.erase a, D x (σ x) :=
      Finset.sum_le_sum fun x _ => hp x (σ x)
    have htot : U < D a b + ∑ x ∈ univ.erase a, (p x + p (σ x)) := by
      linarith
    calc U < D a b + ∑ x ∈ univ.erase a, (p x + p (σ x)) := htot
      _ ≤ D a b + ∑ x ∈ univ.erase a, D x (σ x) := by linarith
      _ = ∑ x, D x (σ x) := by linarith
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := key u v rfl rfl h
    linarith
  · have := key v u (hD v u) (by ring) h
    linarith
