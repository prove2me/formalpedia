-- Prove2me | solution 2 for BkmEntropicCurvature.thm07_T1_T2_persistent_limit_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:19:05.79453+00:00
-- url     : https://prove2.me/submissions/6b3ca10b-550a-4193-906f-4ad18e5c8c5f

theorem solution (gd gu : Int) :
    3 * (gd + gu) * (gd + gu) - (gd - gu) * (gd - gu) = 2 * (gd + gu) * (gd + gu) + 4 * gd * gu := by
  grind
