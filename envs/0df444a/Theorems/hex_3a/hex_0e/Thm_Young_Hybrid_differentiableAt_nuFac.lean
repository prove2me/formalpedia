-- Prove2me | Theorems.hex_3a.hex_0e.Thm_Young_Hybrid_differentiableAt_nuFac
-- name    : Young.Hybrid.differentiableAt_nuFac
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:46.652361+00:00
-- url     : https://prove2.me/theorems/3a0ea5ee-c481-51f2-8ab1-b782b7be1998
-- title:
--   Lemma differentiableAt_nuFac (module ZSeries)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem differentiableAt_nuFac (c : ℕ) {s : ℂ} (hs : 0 < s.re) :
--       DifferentiableAt ℂ (nuFac c) s
--   ```
--
--   It is used in the proofs of `Young.Hybrid.differentiableAt_zCont`, `Young.Hybrid.mellin_shift_zCont`, `Young.Hybrid.tendsto_zCont_residue`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L387-L395

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.differentiableAt_nuFac (c : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (nuFac c) s := by sorry
