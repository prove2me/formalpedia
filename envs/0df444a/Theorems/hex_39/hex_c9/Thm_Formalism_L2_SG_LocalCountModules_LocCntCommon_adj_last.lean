-- Prove2me | Theorems.hex_39.hex_c9.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_adj_last
-- name    : Formalism.L2.SG.LocalCountModules.LocCntCommon.adj_last
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:36:41.691125+00:00
-- url     : https://prove2.me/theorems/39c96089-af54-5b5e-81df-1c14b1ca932a
-- title:
--   Loc Cnt Common: adj last
-- statement:
--   The Loc Cnt Common construction uses the adj last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/AdjLast.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/AdjLast.lean#L24-L36

import Definitions.hex_1a.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_GraphTransport
import Definitions.hex_0b.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_AdjLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.LocCntCommon.adj_last (f f' : Fin (r + 1) → V) :
    (H.Zhat f f').adjugate (Fin.last r) (Fin.last r) = H.Dl f f' r := by sorry
