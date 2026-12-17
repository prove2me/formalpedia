-- Prove2me | Theorems.hex_37.hex_67.Thm_Young_Hybrid_differentiableAt_zCont
-- name    : Young.Hybrid.differentiableAt_zCont
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:49.006168+00:00
-- url     : https://prove2.me/theorems/376790e2-cd34-5e4f-ae7b-19d4e7de028d
-- title:
--   ZCont c d is holomorphic on Re s > 0, s != 1
-- statement:
--   **$zCont c d$ is holomorphic on $Re s > 0$, $s \ne  1$.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L413-L417

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.differentiableAt_zCont (c d : ℕ) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (zCont c d) s := by sorry
