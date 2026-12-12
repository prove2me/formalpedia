-- Prove2me | solution 1 for ImmanantMatching.jacobi_w1_strict_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:54:46.4671+00:00
-- url     : https://prove2.me/submissions/3e5a1461-e928-42cf-a8af-f52063a452fc

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Theorems.hex_e5.hex_a9.Thm_ImmanantMatching_exact_jacobi_index_identity
import Theorems.hex_7e.hex_ea.Thm_ImmanantMatching_jacobiIndex_eq_zero_iff

open ImmanantMatching

theorem solution (s : Nat) (hs : s ≥ 4) :
    2 * s + 1 < twoB2 s 1 := by
  have hid := exact_jacobi_index_identity s 1 (by omega)
  by_cases h0 : jacobiIndex s = 0
  · have hle : s ≤ 3 := (jacobiIndex_eq_zero_iff s).mp h0
    omega
  · omega
