-- Prove2me | Theorems.hex_3f.hex_d3.Thm_ManjiJung2026RS_branch_1_bijOn
-- name    : ManjiJung2026RS.branch_1_bijOn
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:36.230107+00:00
-- url     : https://prove2.me/theorems/3fd33ab7-eba9-5c86-83bc-482efdec7326
-- title:
--   Branch 1 parametrizes (L, -1)
-- statement:
--   θ maps to -(2cos θ + √(2cos 2θ))^2/2 is a bijection from (0, π/4) onto (L, -1).
-- source:
--   J. Manji-Jung, The real roots of the Rudin-Shapiro weight polynomials: proof of a conjecture of Doche and Mendès France, arXiv:2612.15830 (2026), Proof of Theorem 1, branch 1

import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs
import Mathlib

namespace ManjiJung2026RS

open Polynomial

theorem branch_1_bijOn :
    Set.BijOn (fun θ : ℝ => -(2 * Real.cos θ + Real.sqrt (2 * Real.cos (2 * θ))) ^ 2 / 2)
      (Set.Ioo 0 (Real.pi / 4)) (Set.Ioo L (-1)) := by
  sorry

end ManjiJung2026RS
