-- Prove2me | Theorems.hex_1c.hex_24.Thm_RoulletRioul2026_lem_elas_decreasing
-- name    : RoulletRioul2026.lem_elas_decreasing
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T17:23:56.273559+00:00
-- url     : https://prove2.me/theorems/1c2470ac-fec8-5d86-a9f5-d85742722759
-- title:
--   Lemma 5: the elasticity on Z_3 decreases near 0
-- statement:
--   The derivative of E_{S_3} tends to -1/2 as s -> 0+, and E_{S_3} is strictly decreasing on some (0, s_0) with s_0 in (0, 1].
-- source:
--   A. Roullet and O. Rioul, A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma, arXiv:2612.21934 (2026), Lemma 5

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

namespace RoulletRioul2026

open Real Set Filter Topology

theorem lem_elas_decreasing :
    Tendsto (deriv (elasticity phi3)) (𝓝[>] 0) (𝓝 (-1 / 2)) ∧
      ∃ s₀ ∈ Ioc (0 : ℝ) 1, StrictAntiOn (elasticity phi3) (Ioo 0 s₀) := by
  sorry

end RoulletRioul2026
