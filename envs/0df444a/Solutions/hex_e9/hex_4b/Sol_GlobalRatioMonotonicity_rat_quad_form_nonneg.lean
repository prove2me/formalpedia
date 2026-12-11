-- Prove2me | solution 1 for GlobalRatioMonotonicity.rat_quad_form_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:32:00.613289+00:00
-- url     : https://prove2.me/submissions/1ebaee46-0eba-4dba-b95b-9166e4396f86

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM
import Theorems.hex_6c.hex_25.Thm_GlobalRatioMonotonicity_rat_sq_nonneg

open GlobalRatioMonotonicity

theorem solution (u v : Rat) : 0 ≤ u * u + v * v + u * v := by
  have h1 : 0 ≤ (2 * u + v) * (2 * u + v) := rat_sq_nonneg (2 * u + v)
  have h2 : 0 ≤ v * v := rat_sq_nonneg v
  have h3 : 0 ≤ (2 * u + v) * (2 * u + v) + 3 * (v * v) := by grind
  have hid : 4 * (u * u + v * v + u * v) = (2 * u + v) * (2 * u + v) + 3 * (v * v) := by grind
  grind
