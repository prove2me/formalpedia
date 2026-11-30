-- Prove2me | solution 1 for Kyprianou.Ch04.finiteCutoffAtomGraphLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:40:05.086595+00:00
-- url     : https://prove2.me/submissions/90d0bbd0-f0a8-46e6-9428-590d20061219

import Theorems.hex_f1.hex_08.Thm_Kyprianou_Ch04_exercise45CanonicalJumpAtomLimitV1
import Mathlib
open Filter Set Topology
open scoped NNReal Classical
set_option autoImplicit false
/-- Simple finite cutoff atoms identify the exact limiting marked jump. -/
theorem solution (A : Set (ℝ × ℝ)) (F : ℕ → Finset (ℝ × ℝ))
    (e : ℕ → ℝ) (he : Tendsto e atTop (nhds 0)) (t : NNReal) (j : ℝ)
    (hmark : ∀ x : ℝ, ((t:ℝ),x) ∈ A → x ≠ 0)
    (hF : ∀ n p, p ∈ F n ↔ p ∈ A ∧ e n ≤ |p.2|)
    (hinj : ∀ n p, p ∈ F n → ∀ q, q ∈ F n → p.1 = q.1 → p = q)
    (hJ : Tendsto (fun n => ∑ p ∈ F n, if p.1 = (t:ℝ) then p.2 else 0)
      atTop (nhds j)) :
    ∀ x : ℝ, ((t:ℝ),x) ∈ A ↔ j = x ∧ x ≠ 0 := by
  let J (n : ℕ) := ∑ p ∈ F n, if p.1 = (t:ℝ) then p.2 else 0
  apply Kyprianou.Ch04.exercise45CanonicalJumpAtomLimitV1 A e he t J j hJ hmark
  · intro n x hx he'
    have hp : ((t:ℝ),x) ∈ F n := (hF n _).mpr ⟨hx,he'⟩
    change (∑ p ∈ F n, if p.1 = (t:ℝ) then p.2 else 0) = x
    rw [Finset.sum_eq_single_of_mem ((t:ℝ),x) hp]
    · simp
    · intro q hq hne
      have ht : q.1 ≠ (t:ℝ) := fun h => hne (hinj n q hq _ hp h)
      simp [ht]
  · intro n hn
    apply Finset.sum_eq_zero
    intro p hp
    have h := (hF n p).mp hp
    have ht : p.1 ≠ (t:ℝ) := by
      intro ht
      have hpA : ((t:ℝ),p.2) ∈ A := by simpa [← ht] using h.1
      exact (not_lt_of_ge h.2) (hn p.2 hpA)
    simp [ht]
