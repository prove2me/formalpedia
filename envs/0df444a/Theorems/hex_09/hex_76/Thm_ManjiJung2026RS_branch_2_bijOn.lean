-- Prove2me | Theorems.hex_09.hex_76.Thm_ManjiJung2026RS_branch_2_bijOn
-- name    : ManjiJung2026RS.branch_2_bijOn
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:49.270873+00:00
-- url     : https://prove2.me/theorems/097602b9-fbd9-5c4d-9fb4-376601666b9c
-- title:
--   Branch 2 parametrizes (-1, R)
-- statement:
--   θ maps to -(2cos θ - √(2cos 2θ))^2/2 is a bijection from (0, π/4) onto (-1, R).
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Proof of Theorem 1, branch 2

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem branch_2_bijOn :
    Set.BijOn (fun θ : ℝ => -(2 * Real.cos θ - Real.sqrt (2 * Real.cos (2 * θ))) ^ 2 / 2)
      (Set.Ioo 0 (Real.pi / 4)) (Set.Ioo (-1) R) := by
  sorry

end ManjiJung2026RS
