-- Prove2me | Theorems.hex_3a.hex_4f.Thm_Young_Hybrid_isCompact_boxSep
-- name    : Young.Hybrid.isCompact_boxSep
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:41.012991+00:00
-- url     : https://prove2.me/theorems/3a4f7280-d140-50bb-8288-94b7b3bb3f0c
-- title:
--   Lemma isCompact_boxSep (module Separation)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem isCompact_boxSep : IsCompact boxSep
--   ```
--
--   It is used in the proofs of `Young.Hybrid.exists_family_kernel_bound`, `Young.Hybrid.separation`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Separation`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean#L487-L490

import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

theorem Young.Hybrid.isCompact_boxSep : IsCompact boxSep := by sorry
