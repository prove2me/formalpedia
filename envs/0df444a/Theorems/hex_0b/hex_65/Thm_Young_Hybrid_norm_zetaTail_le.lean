-- Prove2me | Theorems.hex_0b.hex_65.Thm_Young_Hybrid_norm_zetaTail_le
-- name    : Young.Hybrid.norm_zetaTail_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:51.454976+00:00
-- url     : https://prove2.me/theorems/0b657161-d4ca-5ba7-8ffb-ad6bbba81180
-- title:
--   |G(s)| <= 1/Re s
-- statement:
--   **$|G(s)| \le  1/Re s$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L577-L594

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid
open MeasureTheory Set

theorem Young.Hybrid.norm_zetaTail_le {s : ℂ} (hs : 0 < s.re) : ‖zetaTail s‖ ≤ 1 / s.re := by sorry
