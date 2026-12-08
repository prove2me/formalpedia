-- Prove2me | solution 1 for MindUpload.PairedTallies.exactFiberOfConnectedPairTallies
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:43:41.078476+00:00
-- url     : https://prove2.me/submissions/25c821fc-4444-4fa2-a128-c3cfc0fe7458

import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Basic

def tally (a b : Bool) : ℕ :=
  (if a then 1 else 0) + (if b then 1 else 0)

theorem solution
    {V : Type*} (edge : V → V → Prop)
    (connected : ∀ u v, Relation.ReflTransGen edge u v)
    (f g : V → Bool) :
    (∀ u v, edge u v → tally (g u) (g v) = tally (f u) (f v)) ↔
      g = f ∨ (g = (fun v => !(f v)) ∧ ∀ u v, edge u v → f u ≠ f v) := by
  have hedge : ∀ u v, edge u v → tally (g u) (g v) = tally (f u) (f v) →
      (g u ≠ f u → g v ≠ f v ∧ f u ≠ f v) ∧ (g u = f u → g v = f v) := by
    intro u v _ h
    cases hfu : f u <;> cases hfv : f v <;> cases hgu : g u <;> cases hgv : g v <;>
      simp [tally, hfu, hfv, hgu, hgv] at h ⊢
  constructor
  · intro h
    by_cases hex : ∃ u, g u ≠ f u
    · obtain ⟨u0, hu0⟩ := hex
      have hall : ∀ v, g v ≠ f v := by
        intro v
        have hpath := connected u0 v
        induction hpath with
        | refl => exact hu0
        | tail _ hbc ih => exact ((hedge _ _ hbc (h _ _ hbc)).1 ih).1
      right
      constructor
      · funext v
        have hv := hall v
        cases hfv : f v <;> cases hgv : g v <;> simp [hfv, hgv] at hv ⊢
      · intro u v huv
        exact ((hedge u v huv (h u v huv)).1 (hall u)).2
    · left
      funext v
      by_cases hgv : g v = f v
      · exact hgv
      · exact (hex ⟨v, hgv⟩).elim
  · intro h
    cases h with
    | inl hgf =>
      intro u v _
      rw [hgf]
    | inr hcomp =>
      obtain ⟨hg, hproper⟩ := hcomp
      intro u v huv
      rw [hg]
      have hne := hproper u v huv
      cases hfu : f u <;> cases hfv : f v <;> simp [tally, hfu, hfv] at hne ⊢
