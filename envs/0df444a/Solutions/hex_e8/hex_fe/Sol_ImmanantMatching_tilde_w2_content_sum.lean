-- Prove2me | solution 1 for ImmanantMatching.tilde_w2_content_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:57:57.882343+00:00
-- url     : https://prove2.me/submissions/8c72fb15-31b9-493c-9559-29d5a3b48a38

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s : Int) :
    (2 - s) + (-s) + (1 - s) + (-s - 1) = -(4 * s - 2) := by
  grind
