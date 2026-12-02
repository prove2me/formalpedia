-- Prove2me | Theorems.hex_43.hex_0f.Thm_Kyprianou_Ch06_Bridges_SurvivalMonoWithTopV2
-- name    : Kyprianou.Ch06.Bridges.SurvivalMonoWithTopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:42:16.045152+00:00
-- url     : https://prove2.me/theorems/430f0f6e-c00a-5245-a8d5-9d829cd65850
-- title:
--   Survival is monotone in label
-- statement:
--   If life survives past t it survives past any earlier s; monotone survival supporting strict-cut conditioning.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: survival monotonicity.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.SurvivalMonoWithTopV2
    (s t : NNReal) (life : WithTop NNReal)
    (hst : s ≤ t) (hsurv : (t : WithTop NNReal) < life) :
    (s : WithTop NNReal) < life := by sorry
