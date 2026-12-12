-- Prove2me | solution 1 for ImmanantMatching.twoColNum_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:00:00.751192+00:00
-- url     : https://prove2.me/submissions/b4b4b3dd-879b-4e6d-9398-9459a700aa2f

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Theorems.hex_89.hex_d1.Thm_ImmanantMatching_sq_nonneg_int

open ImmanantMatching

theorem solution (n k : Int) (hn : n ≥ 5) : twoColNum n k > 0 := by
  unfold twoColNum
  have hsq : (n - 2 * k - 2) ^ 2 ≥ 0 := sq_nonneg_int (n - 2 * k - 2)
  omega
