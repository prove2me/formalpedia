-- Prove2me | Theorems.hex_0f.hex_61.Thm_Young_Hybrid_psiSep_eq_cpow
-- name    : Young.Hybrid.psiSep_eq_cpow
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:15.77191+00:00
-- url     : https://prove2.me/theorems/0f61fd3d-a3d3-5819-8e13-85df7b4949e3
-- title:
--   Lemma psiSep_eq_cpow (module Separation)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem psiSep_eq_cpow (ω₀ : ℝ → ℝ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
--       psiSep ω₀ s y = (ω₀ y : ℂ) * (y : ℂ) ^ (s - 1)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.kernel_eq_fSep`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`. This is one of the headline results of the formalisation.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L405-L408

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.psiSep_eq_cpow (ω₀ : ℝ → ℝ) (s : ℂ) {y : ℝ} (hy : 0 < y) :
    psiSep ω₀ s y = (ω₀ y : ℂ) * (y : ℂ) ^ (s - 1) := by sorry
