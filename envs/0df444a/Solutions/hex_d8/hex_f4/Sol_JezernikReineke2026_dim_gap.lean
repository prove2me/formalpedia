-- Prove2me | solution 1 for JezernikReineke2026.dim_gap
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:11:26.398859+00:00
-- url     : https://prove2.me/submissions/b4bec35e-1edb-4844-a91f-a31aeb82ed9a

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib
open JezernikReineke2026

open Module Filter Topology

theorem solution (n d : ℕ) (hd : 1 ≤ d) (hdn : 2 * d < n) :
    ((n : ℝ) - 1) / 2 ≤ d * ((n : ℝ) - 2 * d) := by
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (2 * d + 1 : ℝ) ≤ n := by exact_mod_cast hdn
  nlinarith [mul_nonneg (show (0:ℝ) ≤ 2 * d - 1 by linarith) (show (0:ℝ) ≤ n - 2 * d - 1 by linarith)]


