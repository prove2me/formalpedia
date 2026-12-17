-- Prove2me | Theorems.hex_31.hex_50.Thm_Young_Hybrid_psiSep_eq_zero_of_lt
-- name    : Young.Hybrid.psiSep_eq_zero_of_lt
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:05.779649+00:00
-- url     : https://prove2.me/theorems/315000da-5a58-58e4-8f70-3c22516f7fa6
-- title:
--   Lemma psiSep_eq_zero_of_lt (module Separation)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem psiSep_eq_zero_of_lt {ω₀ : ℝ → ℝ} (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) (s : ℂ) {y : ℝ}
--       (hy : y ∉ Icc (1 / 2 : ℝ) 2) : psiSep ω₀ s y = 0
--   ```
--
--   It is used in the proofs of `Young.Hybrid.fSep_eq_zero`, `Young.Hybrid.kernel_eq_fSep`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L260-L263

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.psiSep_eq_zero_of_lt {ω₀ : ℝ → ℝ} (hω : tsupport ω₀ ⊆ Icc (1 / 2) 2) (s : ℂ) {y : ℝ}
    (hy : y ∉ Icc (1 / 2 : ℝ) 2) : psiSep ω₀ s y = 0 := by sorry
