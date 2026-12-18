-- Prove2me | Theorems.hex_33.hex_7b.Thm_RoulletRioul2026_lem_entropy_order3
-- name    : RoulletRioul2026.lem_entropy_order3
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T16:56:55.123374+00:00
-- url     : https://prove2.me/theorems/337bc743-a03d-5ae0-9c6d-9e55cd7e323f
-- title:
--   Lemma 3: third-order entropy expansion
-- statement:
--   H(U + A cos(2 pi j / 3 + theta)) = ln 3 - (9/4) A^2 + (9/8) A^3 cos 3 theta + O(A^4), uniformly in theta.
-- source:
--   A. Roullet and O. Rioul, A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma, arXiv:2612.21934 (2026), Lemma 3

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

namespace RoulletRioul2026

open Real Set Filter Topology

theorem lem_entropy_order3 :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ A ∈ Ioo 0 δ, ∀ θ : ℝ,
      |ent (unif3 + cosPert A θ) - (log 3 - 9 / 4 * A ^ 2 + 9 / 8 * A ^ 3 * cos (3 * θ))| ≤
        K * A ^ 4 := by
  sorry

end RoulletRioul2026
