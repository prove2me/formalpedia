-- Prove2me | Theorems.hex_3c.hex_8f.Thm_Young_Hybrid_differentiableOn_eProd
-- name    : Young.Hybrid.differentiableOn_eProd
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:45.030287+00:00
-- url     : https://prove2.me/theorems/3c8f98b7-3309-505b-b3e7-986901f10b56
-- title:
--   P is holomorphic on Re s > 0
-- statement:
--   **$P$ is holomorphic on $Re s > 0$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L166-L176

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.differentiableOn_eProd : DifferentiableOn ℂ eProd {s : ℂ | 0 < s.re} := by sorry
