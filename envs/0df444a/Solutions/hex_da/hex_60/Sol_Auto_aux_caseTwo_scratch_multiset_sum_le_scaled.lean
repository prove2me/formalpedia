-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_multiset_sum_le_scaled
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T10:27:22.225223+00:00
-- url     : https://prove2.me/submissions/5876c7d0-ee85-45bb-9549-d40e56287066

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity


set_option autoImplicit false

theorem solution {α : Type*} (P : Multiset α)
    (f g : α → ℝ) (D : ℝ) (h : ∀ q ∈ P, f q ≤ D * g q) :
    (P.map f).sum ≤ D * (P.map g).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
      have hP : ∀ q ∈ P, f q ≤ D * g q := by
        intro q hq
        exact h q (by simp [hq])
      simp only [Multiset.map_cons, Multiset.sum_cons]
      calc
        f a + (P.map f).sum ≤ D * g a + D * (P.map g).sum :=
          add_le_add (h a (by simp)) (ih hP)
        _ = D * (g a + (P.map g).sum) := by ring
