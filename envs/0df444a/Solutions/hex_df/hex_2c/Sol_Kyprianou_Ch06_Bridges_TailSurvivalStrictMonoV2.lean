-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailSurvivalStrictMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:01:31.261277+00:00
-- url     : https://prove2.me/submissions/13b03ca8-4501-4825-a3b2-3551dca68b17

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (s t : NNReal) (l : WithTop NNReal) (hst : s < t)
    (htl : (t : WithTop NNReal) ≤ l) : (s : WithTop NNReal) < l := by
  have h1 : (s : WithTop NNReal) < (t : WithTop NNReal) := by exact_mod_cast hst
  exact lt_of_lt_of_le h1 htl
