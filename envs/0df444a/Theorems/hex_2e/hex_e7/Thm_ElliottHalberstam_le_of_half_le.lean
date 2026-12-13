-- Prove2me | Theorems.hex_2e.hex_e7.Thm_ElliottHalberstam_le_of_half_le
-- name    : ElliottHalberstam.le_of_half_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:02:42.143491+00:00
-- url     : https://prove2.me/theorems/2ee7e193-3743-5baf-ad72-e46ccda7ac83
-- title:
--   The real-variable step of Estermann's argument
-- statement:
--   Let $0 < d \le 1/8$, $\lambda \ge 0$, $B \ge 1$ and $M \in \mathbb{N}$ with $M \le 4\log(8B) + 2$. If
--   $$\tfrac12 \le \lambda\Big(\frac1d + M(1+d)^{M}\Big),$$
--   then
--   $$d \le 12\,(8B)^{8d}\,\lambda.$$
--
--   _Role:_ converts the Taylor-series inequality into the final lower bound.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelApplication.lean#L60-L108

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.le_of_half_le {d lam B : ℝ} (hd : 0 < d) (hd8 : d ≤ 1 / 8) (hlam : 0 ≤ lam)
    (hB : 1 ≤ B) {M : ℕ} (hM : (M : ℝ) ≤ 4 * Real.log (8 * B) + 2)
    (h : 1 / 2 ≤ lam * (1 / d + M * (1 + d) ^ M)) :
    d ≤ 12 * (8 * B) ^ (8 * d) * lam := by sorry
