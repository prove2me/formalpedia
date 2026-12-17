-- Prove2me | Theorems.hex_03.hex_da.Thm_Young_Hybrid_isOpen_rhp
-- name    : Young.Hybrid.isOpen_rhp
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:02.613428+00:00
-- url     : https://prove2.me/theorems/03dadf6b-e070-5070-ad28-9b8ff1416de8
-- title:
--   Lemma isOpen_rhp (module GammaRatio)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem isOpen_rhp : IsOpen rhp
--   ```
--
--   It is used in the proofs of `Young.Hybrid.Gamma_horiz`, `Young.Hybrid.differentiableOn_digamma_rhp`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaRatio`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean#L472-L472

import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem Young.Hybrid.isOpen_rhp : IsOpen rhp := by sorry
