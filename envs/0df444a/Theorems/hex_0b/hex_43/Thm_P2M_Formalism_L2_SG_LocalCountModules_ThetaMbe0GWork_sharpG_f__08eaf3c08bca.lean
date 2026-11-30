-- Prove2me | Theorems.hex_0b.hex_43.Thm_P2M_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_sharpG_f__08eaf3c08bca
-- name    : P2M_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_sharpG_f__08eaf3c08bca
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:47:53.880134+00:00
-- url     : https://prove2.me/theorems/0b432cc0-428d-5d07-a4b9-2311df7b121b
-- title:
--   P2 M Formalism L2 SG Local Count Modules Theta Mbe0 GWork sharp G f  08eaf3c08bca: P2 M Formalism L2 SG Local Count Modules Theta Mbe0 GWork sharp G f  08eaf3c08bca
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Theta Mbe0 GWork sharp G f  08eaf3c08bca construction uses the P2 M Formalism L2 SG Local Count Modules Theta Mbe0 GWork sharp G f  08eaf3c08bca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/MemSpanOfSharpG.lean#L197-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/MemSpanOfSharpG.lean#L197-L201

import Definitions.hex_d3.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_DetAddCor
import Definitions.hex_3e.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_CoordLHolds
import Definitions.hex_e7.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_MemSpanOfSharpG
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}

theorem P2M_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_sharpG_f__08eaf3c08bca {g : SplitG M.L} {t : Term V M r} (hg : GoodG H g t) (u : ↥(MMsharp H t))
    (a : Fin (r + 1)) : H.h u (t.f' a) = (sharpEquiv H t (unit_gramHG H hg) u (Sum.inl a) : E) +
      algebraMap F E (g.q : F) * (sharpEquiv H t (unit_gramHG H hg) u (Sum.inr a) : E) := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«ThetaMbe0GWork».«sharpG_f'» := P2M_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_sharpG_f__08eaf3c08bca
