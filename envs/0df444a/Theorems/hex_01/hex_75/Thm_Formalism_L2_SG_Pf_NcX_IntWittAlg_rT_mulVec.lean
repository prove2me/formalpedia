-- Prove2me | Theorems.hex_01.hex_75.Thm_Formalism_L2_SG_Pf_NcX_IntWittAlg_rT_mulVec
-- name    : Formalism.L2.SG.Pf.NcX.IntWittAlg.rT_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:06:35.659709+00:00
-- url     : https://prove2.me/theorems/017576db-b7ad-5f13-8f95-9e4eb3c8107c
-- title:
--   Int Witt Alg: r T mul Vec
-- statement:
--   The Int Witt Alg construction uses the r T mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittAlg.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcXIntWittAlg.lean#L96-L99

import Mathlib
import Definitions.hex_9a.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittSt
import Definitions.hex_cc.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXIntWittAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcX Formalism.L2.SG.Pf.NcX.IntWittAlg
open Matrix Formalism.UG
variable {S : Type} [CommRing S] (s : S →+* S) {n : ℕ} (J : Matrix (Fin n) (Fin n) S)

theorem Formalism.L2.SG.Pf.NcX.IntWittAlg.rT_mulVec (u : Fin n → S) (ci lam : S) (z : Fin n → S) :
    rT s J u ci lam *ᵥ z = s lam • (z - (ci * hform s J u z) • u) := by sorry
