-- Prove2me | solution 1 for GlobalTheory.CuspFrom.OrbitThick.min_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:44:04.129022+00:00
-- url     : https://prove2.me/submissions/540a97c3-80d6-4de6-81a1-57bdf71574fd

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

open scoped BigOperators

theorem solution {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) {δ : ℝ} (h : δ ≤ ∏ i, a i) :
    min 1 δ ≤ ∑ i, a i := by
  classical
  by_cases hs : 1 ≤ ∑ i, a i
  · exact (min_le_left 1 δ).trans hs
  · have hsingle : ∀ i, a i ≤ ∑ j, a j := fun i =>
      Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
    have hle : ∀ i, a i ≤ 1 := fun i =>
      (hsingle i).trans (le_of_lt (lt_of_not_ge hs))
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hp : ∏ j, a j ≤ a i := by
      simpa using
        (Finset.prod_le_prod_of_subset_of_le_one
          (s := {i}) (t := Finset.univ) (f := a)
          (Finset.subset_univ _) (fun j _ => ha j) (fun j _ _ => hle j))
    exact (min_le_right 1 δ).trans (h.trans (hp.trans (hsingle i)))

#print axioms solution
