-- Prove2me | Theorems.hex_1e.hex_55.Thm_Young_Hybrid_hasDerivAt_Gamma_rhp
-- name    : Young.Hybrid.hasDerivAt_Gamma_rhp
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:52.914661+00:00
-- url     : https://prove2.me/theorems/1e55a4be-34dc-53b1-b614-f5af23657c08
-- title:
--   Lemma hasDerivAt_Gamma_rhp (module GammaRatio)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem hasDerivAt_Gamma_rhp {s : ℂ} (hs : 0 < s.re) :
--       HasDerivAt Complex.Gamma (Complex.digamma s * Complex.Gamma s) s
--   ```
--
--   It is used in the proofs of `Young.Hybrid.Gamma_horiz`, `Young.Hybrid.hasDerivAt_GammaR`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaRatio`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean#L488-L494

import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem Young.Hybrid.hasDerivAt_Gamma_rhp {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Complex.Gamma (Complex.digamma s * Complex.Gamma s) s := by sorry
