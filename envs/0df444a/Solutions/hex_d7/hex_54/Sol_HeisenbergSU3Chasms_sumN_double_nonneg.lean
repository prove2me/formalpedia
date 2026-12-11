-- Prove2me | solution 1 for HeisenbergSU3Chasms.sumN_double_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:02:29.564021+00:00
-- url     : https://prove2.me/submissions/a2fbc75e-2730-4447-afb2-04bc7af793d3

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f : Nat → Nat → Rat)
    (h : ∀ i j, i < n → j < n → 0 ≤ f i j) :
    0 ≤ sumN n (fun i => sumN n (fun j => f i j)) := by
  have gen : ∀ (m : Nat) (g : Nat → Rat), (∀ i, i < m → 0 ≤ g i) → 0 ≤ sumN m g := by
    intro m
    induction m with
    | zero => intro g _; simp [sumN]
    | succ k ih =>
      intro g hg
      simp only [sumN]
      have := ih g (fun i hi => hg i (by omega))
      have := hg k (by omega)
      linarith
  apply gen
  intro i hi
  apply gen
  intro j hj
  exact h i j hi hj
