-- Prove2me | Theorems.hex_17.hex_8c.Thm_Young_Hybrid_primeProd_pos
-- name    : Young.Hybrid.primeProd_pos
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:43:43.342903+00:00
-- url     : https://prove2.me/theorems/178c10e7-31e7-5443-bf09-dbc25cef0403
-- title:
--   Lemma primeProd_pos (module DualMobius)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem primeProd_pos {M : ℕ} {t : Finset ℕ} (ht : t ⊆ M.primeFactors) : 0 < primeProd t
--   ```
--
--   It is used in the proofs of `Young.Hybrid.dualFac_expand`, `Young.Hybrid.norm_mobCoef_le`, `Young.Hybrid.primeProd_ne_zero`, `Young.Hybrid.sum_mob_polar0`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualMobius`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualMobius.lean#L32-L33

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

set_option maxHeartbeats 1600000
open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.primeProd_pos {M : ℕ} {t : Finset ℕ} (ht : t ⊆ M.primeFactors) : 0 < primeProd t := by sorry
