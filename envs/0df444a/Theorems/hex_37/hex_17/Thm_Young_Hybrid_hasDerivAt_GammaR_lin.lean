-- Prove2me | Theorems.hex_37.hex_17.Thm_Young_Hybrid_hasDerivAt_GammaR_lin
-- name    : Young.Hybrid.hasDerivAt_GammaR_lin
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:19:49.67615+00:00
-- url     : https://prove2.me/theorems/371729c5-1674-5ad5-9bc8-4b108b708cf4
-- title:
--   Lemma hasDerivAt_GammaR_lin (module GammaDeriv)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem hasDerivAt_Gammaℝ_lin {c k w : ℂ} (h : 0 < (c + w * k).re) :
--       HasDerivAt (fun w ↦ Complex.Gammaℝ (c + w * k)) (Complex.Gammaℝ (c + w * k) *
--         (Complex.digamma ((c + w * k) / 2) / 2 - Complex.log Real.pi / 2) * k) w
--   ```
--
--   It is used in the proofs of `Young.Hybrid.hasDerivAt_gammaFac`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `GammaDeriv`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaDeriv.lean#L181-L185

import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

open Filter Topology Set Metric
open Young
open Young.Hybrid

theorem Young.Hybrid.hasDerivAt_GammaR_lin {c k w : ℂ} (h : 0 < (c + w * k).re) :
    HasDerivAt (fun w ↦ Complex.Gammaℝ (c + w * k)) (Complex.Gammaℝ (c + w * k) *
      (Complex.digamma ((c + w * k) / 2) / 2 - Complex.log Real.pi / 2) * k) w := by sorry
