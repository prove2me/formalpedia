-- Prove2me | Theorems.hex_33.hex_41.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_gramG_scale
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.gramG_scale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:19.570803+00:00
-- url     : https://prove2.me/theorems/3341fec3-e098-52d1-87d8-00f26b57526b
-- title:
--   Theta Mbe0 GWork: gram G scale
-- statement:
--   The Theta Mbe0 GWork construction uses the gram G scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScCApplyInlInl.lean#L59-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/ScCApplyInlInl.lean#L59-L76

import Definitions.hex_99.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScaleB
import Definitions.hex_8d.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ThetaGC
import Definitions.hex_a5.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_ScCApplyInlInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {E : Type} [CommRing E] (cj : E →+* E) (qi : E) {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.gramG_scale (hcj : ∀ x, cj (cj x) = x) (α T T' : E) (hα : α * cj α = 1)
    (hqi : cj qi = qi) (hT : cj T = T) (hT' : cj T' = T') (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    gramG cj qi (Zh * dlast r α) T T' =
      (scC r α ((α - 1) * qi)).transpose * gramG cj qi Zh T T' * (scC r α ((α - 1) * qi)).map cj := by sorry
