-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.joint_cut_projection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:09:22.333452+00:00
-- url     : https://prove2.me/submissions/f22ef595-a903-476e-8178-6336c97364fb

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (C : ι → Type) (f : (i : ι) → C i → ℝ)
    (x : (i : ι) → C i) :
    -- x is a minimum joint cut (its value is the sum of component values) iff
    -- every component of x is a minimum cut of its own component network
    (∀ y : (i : ι) → C i, (∑ i, f i (x i)) ≤ ∑ i, f i (y i)) ↔
      ∀ (i : ι) (z : C i), f i (x i) ≤ f i z := by
  constructor
  · intro hmin i z
    have h := hmin (Function.update x i z)
    have hsplit : ∀ y : (j : ι) → C j,
        (∑ j, f j (y j)) = f i (y i) + ∑ j ∈ Finset.univ.erase i, f j (y j) := by
      intro y
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hrest : (∑ j ∈ Finset.univ.erase i, f j (Function.update x i z j)) =
        ∑ j ∈ Finset.univ.erase i, f j (x j) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsplit x, hsplit (Function.update x i z), hrest, Function.update_self] at h
    linarith
  · intro hcomp y
    exact Finset.sum_le_sum fun i _ => hcomp i (y i)
