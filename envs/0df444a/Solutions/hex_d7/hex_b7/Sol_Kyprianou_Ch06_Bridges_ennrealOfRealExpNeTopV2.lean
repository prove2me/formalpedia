-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ennrealOfRealExpNeTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:50:16.233342+00:00
-- url     : https://prove2.me/submissions/ff6860b7-440c-457f-b25f-84da410ad9e9

import Mathlib
set_option autoImplicit false
open scoped NNReal ENNReal

theorem solution (x : Real) : ENNReal.ofReal (Real.exp x) ≠ ⊤ := by
  exact ENNReal.ofReal_ne_top
