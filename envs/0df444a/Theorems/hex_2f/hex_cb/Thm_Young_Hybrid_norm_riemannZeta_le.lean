-- Prove2me | Theorems.hex_2f.hex_cb.Thm_Young_Hybrid_norm_riemannZeta_le
-- name    : Young.Hybrid.norm_riemannZeta_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:51.641473+00:00
-- url     : https://prove2.me/theorems/2fcb5e4c-ad2b-5e39-8a1b-0bd036c58087
-- title:
--   The bound for zeta on the strip
-- statement:
--   **The bound for $\zeta $ on the strip**: for $Re s \ge  \varepsilon  > 0$, $s \ne  1$, $|\zeta (s)| \le  1/|s - 1| + 1 + |s|/\varepsilon $.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L675-L688

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid
open MeasureTheory Set

theorem Young.Hybrid.norm_riemannZeta_le {ε : ℝ} (hε : 0 < ε) {s : ℂ} (hs : ε ≤ s.re) (h1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s - 1‖⁻¹ + 1 + ‖s‖ / ε := by sorry
