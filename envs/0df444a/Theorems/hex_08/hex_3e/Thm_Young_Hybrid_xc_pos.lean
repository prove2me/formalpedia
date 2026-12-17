-- Prove2me | Theorems.hex_08.hex_3e.Thm_Young_Hybrid_xc_pos
-- name    : Young.Hybrid.xc_pos
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:08.973375+00:00
-- url     : https://prove2.me/theorems/083eee34-8627-5a7b-92ea-ba42670df3d6
-- title:
--   Lemma xc_pos (module PairSplit)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem xc_pos (c : CopPair) : 0 < xc c
--   ```
--
--   It is used in the proofs of `Young.Hybrid.continuous_e2Int`, `Young.Hybrid.e2_family_bound`, `Young.Hybrid.norm_e2Int_le`, `Young.Hybrid.pairKernel_mob`, `Young.Hybrid.pairKernel_split`, `Young.Hybrid.piece_split`, `Young.Hybrid.summable_pairCoef_dualW`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairSplit.lean#L105-L105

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
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.xc_pos (c : CopPair) : 0 < xc c := by sorry
