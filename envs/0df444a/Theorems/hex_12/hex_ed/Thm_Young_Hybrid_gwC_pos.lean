-- Prove2me | Theorems.hex_12.hex_ed.Thm_Young_Hybrid_gwC_pos
-- name    : Young.Hybrid.gwC_pos
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:28.984915+00:00
-- url     : https://prove2.me/theorems/12ed4940-5652-5a2e-904b-9d701ee26f59
-- title:
--   Lemma gwC_pos (module GaussWeight)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem gwC_pos : 0 < gwC
--   ```
--
--   It is used in the proofs of `Young.Hybrid.lgw_pos`, `Young.Hybrid.norm_gwM`, `Young.Hybrid.norm_gwM_mul_pow_le`, `Young.Hybrid.summable_lgw_pairs`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GaussWeight`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GaussWeight.lean#L30-L30

import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.gwC_pos : 0 < gwC := by sorry
