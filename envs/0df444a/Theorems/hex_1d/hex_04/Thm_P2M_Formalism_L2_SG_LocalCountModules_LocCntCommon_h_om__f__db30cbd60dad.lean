-- Prove2me | Theorems.hex_1d.hex_04.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om__f__db30cbd60dad
-- name    : P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om__f__db30cbd60dad
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:51.362134+00:00
-- url     : https://prove2.me/theorems/1d04de91-3cde-58ef-8bd8-5b155d45c6ca
-- title:
--   P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om  f  db30cbd60dad: P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om  f  db30cbd60dad
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om  f  db30cbd60dad construction uses the P2 M Formalism L2 SG Local Count Modules Loc Cnt Common h om  f  db30cbd60dad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/AdjLast.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/AdjLast.lean#L38-L47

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

theorem P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om__f__db30cbd60dad (f f' : Fin (r + 1) → V) (T' : F) (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T')
    (hD0 : H.Dl f f' r = 0) (b : Fin (r + 1)) : H.h (H.om' f f') (f' b) = 0 := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«LocCntCommon».«h_om'_f'» := P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_om__f__db30cbd60dad
