-- Prove2me | Theorems.hex_27.hex_42.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om__f_4f4ef22298a3
-- name    : P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om__f_4f4ef22298a3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:10:40.216142+00:00
-- url     : https://prove2.me/theorems/2742afd5-6559-52db-93d6-d3430d8f2e0b
-- title:
--   P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om  f 4f4ef22298a3: P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om  f 4f4ef22298a3
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om  f 4f4ef22298a3 construction uses the P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om  f 4f4ef22298a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemPerpSpanIff.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemPerpSpanIff.lean#L31-L39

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

theorem P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om__f_4f4ef22298a3 (f f' : Fin (r + 1) → V) (a : Fin (r + 1)) :
    H.h (H.om' f f') (f a) = if a = Fin.last r then (H.Zhat f f').det else 0 := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«LocCntCommon».«h_om'_f» := P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om__f_4f4ef22298a3
