-- Prove2me | solution 1 for GlobalTheory.LatJet.count_cons_eq_single_add
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:09:32.876842+00:00
-- url     : https://prove2.me/submissions/e5b0d753-a9fb-4fbc-abbc-d141a422455b

import Mathlib

open scoped Classical

theorem solution {I : Type} [DecidableEq I] (a : I) (l : List I) (i : I) :
    (a :: l).count i = (Pi.single a 1 : I → ℕ) i + l.count i := by
  by_cases h : i = a
  · subst h; simp [List.count_cons, Pi.single_eq_same, add_comm]
  · simp [List.count_cons, Pi.single_eq_of_ne h, Ne.symm h, h]
