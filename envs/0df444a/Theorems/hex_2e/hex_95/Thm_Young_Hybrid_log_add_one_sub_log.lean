-- Prove2me | Theorems.hex_2e.hex_95.Thm_Young_Hybrid_log_add_one_sub_log
-- name    : Young.Hybrid.log_add_one_sub_log
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:19.831044+00:00
-- url     : https://prove2.me/theorems/2e9542e5-a020-57b9-8b2b-669f6eef2d74
-- title:
--   The trapezoid rule for 1/(w + t) on [0, 1], with its exact error term
-- statement:
--   The trapezoid rule for $1/(w + t)$ on $[0, 1]$, with its exact error term.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaRatio`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean#L263-L310

import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem Young.Hybrid.log_add_one_sub_log {w : ℂ} (hw : 0 < w.re) :
    Complex.log (w + 1) - Complex.log w =
      (1 / w + 1 / (w + 1)) / 2 -
        ∫ t in (0 : ℝ)..1, ((t : ℂ) * (1 - t)) / (w * (w + 1) * (w + t)) := by sorry
