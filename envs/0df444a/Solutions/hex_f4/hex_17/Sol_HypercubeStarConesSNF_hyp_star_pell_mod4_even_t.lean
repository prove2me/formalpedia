-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_pell_mod4_even_t
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:21:45.264903+00:00
-- url     : https://prove2.me/submissions/16c5e997-57f3-445d-9c23-95670ea46c6a

import Mathlib
theorem solution (q : Nat) :
    (2 * (4 * q + 2) + 2) % 4 = 2 ∧ (4 * q + 2) % 4 = 2 := by omega
