-- Prove2me | Theorems.hex_0e.hex_21.Thm_Young_Hybrid_hasDerivAt_gammaFac_mul_gfL
-- name    : Young.Hybrid.hasDerivAt_gammaFac_mul_gfL
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:18:59.989103+00:00
-- url     : https://prove2.me/theorems/0e213100-ac78-537f-aa76-61f3c42d95ea
-- title:
--   Lemma hasDerivAt_gammaFac_mul_gfL (module GammaDeriv)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem hasDerivAt_gammaFac_mul_gfL {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (r : ℝ) :
--       HasDerivAt (fun r : ℝ ↦ gammaFac s r * gfL s r)
--         (gammaFac s r * (gfL s r ^ 2 + gfL' s r)) r
--   ```
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaDeriv`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaDeriv.lean#L248-L254

import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology Set Metric
open Young
open Young.Hybrid

theorem Young.Hybrid.hasDerivAt_gammaFac_mul_gfL {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ gammaFac s r * gfL s r)
      (gammaFac s r * (gfL s r ^ 2 + gfL' s r)) r := by sorry
