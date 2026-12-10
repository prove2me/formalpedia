-- Prove2me | solution 1 for BrauerEPRMatching.covering_matching_refinement
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:56:09.180918+00:00
-- url     : https://prove2.me/submissions/d27f9a2e-1bfd-44a9-9c5e-00dad284ed6b

import Theorems.hex_45.hex_b8.Thm_BrauerEPRMatching_column_sum_decomposition
import Theorems.hex_6f.hex_d3.Thm_BrauerEPRMatching_column_sum_matching_bound

open BrauerEPRMatching

theorem solution (d w_M w_F W nu : Int)
    (hd : 2 ≤ d) (hF : w_F ≤ W) (hM : w_M ≤ nu) :
    d * w_M + (w_F - w_M) ≤ W + (d - 1) * nu := by
  rw [column_sum_decomposition]
  exact column_sum_matching_bound d w_M w_F W nu (by omega) hF hM
