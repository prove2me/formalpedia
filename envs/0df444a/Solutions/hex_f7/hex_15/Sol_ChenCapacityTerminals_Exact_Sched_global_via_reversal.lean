-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.global_via_reversal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:11:05.720807+00:00
-- url     : https://prove2.me/submissions/1965b016-bd8a-4805-ba79-7fe8ce31d64b

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Finset in
theorem solution {V E : Type} [Fintype V] [DecidableEq V] (arcs : Finset E) (tl hd : E → V)
    (c : E → ℝ) (r : V) (A B : ℝ)
    -- A is a lower bound for rooted sink sides of G (sides avoiding r) ...
    (hA : ∀ S : Finset V, r ∉ S →
      A ≤ arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0)
    -- ... and B for rooted sink sides of the reversal G^rev (arc e runs hd e → tl e)
    (hB : ∀ T : Finset V, r ∉ T →
      B ≤ arcs.sum fun e => if hd e ∉ T ∧ tl e ∈ T then c e else 0) :
    -- a sink side of G has the same value as its complement in the reversal
    (∀ S : Finset V,
      (arcs.sum fun e => if hd e ∉ Sᶜ ∧ tl e ∈ Sᶜ then c e else 0) =
        arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) ∧
    -- every sink side of G excludes r, or its complement does
    (∀ S : Finset V, r ∉ S ∨ r ∉ Sᶜ) ∧
    -- hence min(A, B) lower-bounds every directed cut of G
    (∀ S : Finset V,
      min A B ≤ arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0) := by
  have hrev : ∀ S : Finset V,
      (arcs.sum fun e => if hd e ∉ Sᶜ ∧ tl e ∈ Sᶜ then c e else 0) =
        arcs.sum fun e => if tl e ∉ S ∧ hd e ∈ S then c e else 0 := by
    intro S
    apply sum_congr rfl
    intro e _
    simp only [mem_compl, not_not]
    by_cases h1 : tl e ∈ S <;> by_cases h2 : hd e ∈ S <;> simp [h1, h2]
  have hside : ∀ S : Finset V, r ∉ S ∨ r ∉ Sᶜ := by
    intro S
    by_cases h : r ∈ S
    · right; simpa using h
    · left; exact h
  refine ⟨hrev, hside, fun S => ?_⟩
  rcases hside S with h | h
  · exact le_trans (min_le_left _ _) (hA S h)
  · have := hB Sᶜ h
    rw [hrev S] at this
    exact le_trans (min_le_right _ _) this
