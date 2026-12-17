-- Prove2me | Theorems.hex_3d.hex_9e.Thm_Young_Hybrid_LSeries_etaF
-- name    : Young.Hybrid.LSeries_etaF
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:02.681164+00:00
-- url     : https://prove2.me/theorems/3d9e49d9-8ec1-550e-b59a-97fd6ec1bb13
-- title:
--   Lemma LSeries_etaF (module LFunGrowth)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem LSeries_etaF {s : ℂ} (hs : 1 < s.re) :
--       LSeries etaF s = (1 - 2 ^ (1 - s)) * riemannZeta s
--   ```
--
--   It is used in the proofs of `Young.Hybrid.zeta_growth`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunGrowth`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunGrowth.lean#L392-L434

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

theorem Young.Hybrid.LSeries_etaF {s : ℂ} (hs : 1 < s.re) :
    LSeries etaF s = (1 - 2 ^ (1 - s)) * riemannZeta s := by sorry
