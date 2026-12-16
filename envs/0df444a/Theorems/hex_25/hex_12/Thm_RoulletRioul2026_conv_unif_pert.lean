-- Prove2me | Theorems.hex_25.hex_12.Thm_RoulletRioul2026_conv_unif_pert
-- name    : RoulletRioul2026.conv_unif_pert
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T17:25:28.141027+00:00
-- url     : https://prove2.me/theorems/25120e32-0a9f-5e13-ae18-8d4abe04bdd4
-- title:
--   Equation (13): (U + epsilon) * (U + delta) = U + epsilon * delta
-- statement:
--   For zero-sum perturbations epsilon, delta on Z_3, the convolution of U + epsilon and U + delta is U + epsilon * delta.
-- source:
--   A. Roullet and O. Rioul, A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma, arXiv:2612.21934 (2026), Equation (13)

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

namespace RoulletRioul2026

open Real Set Filter Topology

theorem conv_unif_pert (ε δ : ZMod 3 → ℝ) (hε : ∑ j, ε j = 0) (hδ : ∑ j, δ j = 0) :
    conv (unif3 + ε) (unif3 + δ) = unif3 + conv ε δ := by
  sorry

end RoulletRioul2026
