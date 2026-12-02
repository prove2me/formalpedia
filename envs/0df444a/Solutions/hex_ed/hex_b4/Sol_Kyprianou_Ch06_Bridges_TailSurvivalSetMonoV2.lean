-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailSurvivalSetMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:02:03.970964+00:00
-- url     : https://prove2.me/submissions/082a425f-9ab7-4c8c-bc3b-63230f38fbed

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (s t : NNReal) (hst : s ≤ t) :
    {l : WithTop NNReal | (t : WithTop NNReal) < l} ⊆ {l : WithTop NNReal | (s : WithTop NNReal) < l} := by
  intro l hl
  simp only [Set.mem_ofPred_eq] at hl ⊢
  have h1 : (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by exact_mod_cast hst
  exact lt_of_le_of_lt h1 hl
