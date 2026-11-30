-- Prove2me | Theorems.hex_3a.hex_de.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_sum_iotaOne
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.firstProj_sum_iotaOne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:53:57.853122+00:00
-- url     : https://prove2.me/theorems/3ade75b8-1d97-5321-92b2-f8aa9e472a5b
-- title:
--   Theta Mbe0 GWork: first Proj sum iota One
-- statement:
--   The Theta Mbe0 GWork construction uses the first Proj sum iota One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/SecondProjConjEqFirstProj.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitaryGramLifts/SecondProjConjEqFirstProj.lean#L52-L57

import Definitions.hex_6b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ZzMinusSecondProjTranspose
import Definitions.hex_8d.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_ExistsUnitShift
import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_SecondProjConjEqFirstProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.firstProj_sum_iotaOne (hs : M.split = some g) (l : Fin (r + 1) → M.R) (c : Ix r → E) :
    ph1 g (∑ i, ((iota1 hs l i : M.L.O) : E) * c i) =
      ∑ a, ph1 g (l a : E) * ph1 g (c (Sum.inl a)) +
        ∑ a, (ph2 g (l a : E) - ph1 g (l a : E)) / (g.q : F) * ph1 g (c (Sum.inr a)) := by sorry
