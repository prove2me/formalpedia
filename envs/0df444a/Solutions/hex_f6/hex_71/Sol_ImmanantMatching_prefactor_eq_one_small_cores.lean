-- Prove2me | solution 1 for ImmanantMatching.prefactor_eq_one_small_cores
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:56:22.530917+00:00
-- url     : https://prove2.me/submissions/0b956c0a-ae3e-42eb-bdc1-3d153ce3e281

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (s : Nat) (hs : s ≤ 3) :
    (coreSize s + 2) * (coreSize s + 1) = 2 * (2 * s + 1) * (coreSize s / 2 + 1) := by
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
