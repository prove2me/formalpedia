-- Prove2me | Theorems.hex_04.hex_1b.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_image__8512a0bf873d
-- name    : P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_image__8512a0bf873d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:45.961394+00:00
-- url     : https://prove2.me/theorems/041b6a8b-ea71-5836-9763-654eb44a130a
-- title:
--   P2 M Formalism L2 SG Local Count Modules Loc Cnt Common gam image  8512a0bf873d: P2 M Formalism L2 SG Local Count Modules Loc Cnt Common gam image  8512a0bf873d
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Loc Cnt Common gam image  8512a0bf873d construction uses the P2 M Formalism L2 SG Local Count Modules Loc Cnt Common gam image  8512a0bf873d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemSpanOfSharp.lean#L80-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemSpanOfSharp.lean#L80-L118

import Definitions.hex_d8.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_DlRSwapZero
import Definitions.hex_ba.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemSpanOfSharp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_image__8512a0bf873d {t : Term V M r} (hg : GoodL H t) :
    (fun p => (Psi H hg p.1, PcL' H hg p.2)) '' Gam' H t =
      GamC' M.L.O (M.L.cj : E →+* E) (H.Zhat t.f t.f') (algebraMap F E t.T) (algebraMap F E t.T') := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«LocCntCommon».«gam_image'» := P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_gam_image__8512a0bf873d
