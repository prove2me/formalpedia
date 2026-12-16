-- Prove2me | solution 1 for GlobalTheory.SchACosets.schwartz_sum_apply
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:31:36.987592+00:00
-- url     : https://prove2.me/submissions/b7d557e6-926b-4b63-81df-212ae9a2df19

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
set_option autoImplicit false
open scoped BigOperators

theorem solution {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι)
    (f : ι → SchwartzMap E ℂ) (x : E) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]
