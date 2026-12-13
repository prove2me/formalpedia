-- Prove2me | Theorems.hex_15.hex_5e.Thm_ElliottHalberstam_exists_pow_log_le_sqrt
-- name    : ElliottHalberstam.exists_pow_log_le_sqrt
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:15:24.456094+00:00
-- url     : https://prove2.me/theorems/155e4305-14d9-52f4-8d88-bd9d7fa32f06
-- title:
--   Powers of log are o(√x)
-- statement:
--   For every $j \in \mathbb N$ there is $K \ge 1$ such that $(2 + \log x)^j \le K\sqrt x$ for all real $x \ge 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/DirichletSeriesBounds.lean#L225-L235

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.exists_pow_log_le_sqrt (j : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ x : ℝ, 1 ≤ x → (2 + Real.log x) ^ j ≤ K * √x := by sorry
