-- Prove2me | Theorems.hex_17.hex_c1.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_omQ_f__0478dba7dd63
-- name    : P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_omQ_f__0478dba7dd63
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:43.916009+00:00
-- url     : https://prove2.me/theorems/17c183d3-7ce3-5134-ad5e-f0f65a14fe3d
-- title:
--   P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om Q f  0478dba7dd63: P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om Q f  0478dba7dd63
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om Q f  0478dba7dd63 construction uses the P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om Q f  0478dba7dd63 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemPerpSpanIff.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemPerpSpanIff.lean#L66-L71

import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
import Definitions.hex_6c.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemPerpSpanIff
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

theorem P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_omQ_f__0478dba7dd63 (f f' : Fin (r + 1) → V) (hD : IsUnit (H.Dl f f' (r + 1))) (b : Fin (r + 1)) :
    H.h (omQ H f f') (f' b) = if b = Fin.last r then 1 else 0 := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«LocCntCommon».«h_omQ_f'» := P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_omQ_f__0478dba7dd63
