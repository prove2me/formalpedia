-- Prove2me | Theorems.hex_2e.hex_ed.Thm_Young_Hybrid_abs_re_digamma_sub_log_le
-- name    : Young.Hybrid.abs_re_digamma_sub_log_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:45.217722+00:00
-- url     : https://prove2.me/theorems/2eed4952-536f-5f77-a6ff-c464d7b0d658
-- title:
--   Lemma abs_re_digamma_sub_log_le (module GammaRatio)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem abs_re_digamma_sub_log_le {δ A : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x b : ℝ}
--       (hx : δ ≤ x) (hxA : x ≤ A) :
--       |(Complex.digamma (x + b * Complex.I)).re - Real.log (1 + |b|)| ≤
--         1 / (2 * δ) + (1 / δ ^ 3 + 1 / δ ^ 2) / 3 + Real.log (A + 1) + Real.log (2 / δ)
--   ```
--
--   It is used in the proofs of `Young.Hybrid.norm_Gamma_ratio_bounds`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaRatio`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean#L561-L615

import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem Young.Hybrid.abs_re_digamma_sub_log_le {δ A : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x b : ℝ}
    (hx : δ ≤ x) (hxA : x ≤ A) :
    |(Complex.digamma (x + b * Complex.I)).re - Real.log (1 + |b|)| ≤
      1 / (2 * δ) + (1 / δ ^ 3 + 1 / δ ^ 2) / 3 + Real.log (A + 1) + Real.log (2 / δ) := by sorry
