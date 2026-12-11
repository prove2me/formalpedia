-- Prove2me | solution 1 for BkmEntropicCurvature.thm07_T1_T2_persistent_limit_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:17:57.861303+00:00
-- url     : https://prove2.me/submissions/96815818-0e0e-4ceb-8218-13ffecc3a2b6

import Mathlib.Tactic
theorem solution (gd gu : Int) :
    3 * (gd + gu) * (gd + gu) - (gd - gu) * (gd - gu) = 2 * (gd + gu) * (gd + gu) + 4 * gd * gu := by ring
