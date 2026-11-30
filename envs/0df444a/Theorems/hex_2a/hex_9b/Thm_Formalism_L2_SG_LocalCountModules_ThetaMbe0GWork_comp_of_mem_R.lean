-- Prove2me | Theorems.hex_2a.hex_9b.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_comp_of_mem_R
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.comp_of_mem_R
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:57:32.067833+00:00
-- url     : https://prove2.me/theorems/2a9bd27d-1b69-5205-83d0-2dae0999ef44
-- title:
--   Theta Mbe0 GWork: comp of mem R
-- statement:
--   The Theta Mbe0 GWork construction uses the comp of mem R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/CompOfMemR.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/CompOfMemR.lean#L39-L56

import Definitions.hex_e7.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_MemSpanOfSharpG
import Definitions.hex_08.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CompOfMemR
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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.comp_of_mem_R {M : Model F E} {g : SplitG M.L} (hs : M.split = some g) {x : E} (hx : x ∈ M.R) :
    (g.e x).1 ∈ 𝒪[F] ∧ (g.e x).2 ∈ 𝒪[F] ∧ ∃ c : 𝒪[F], (g.e x).1 - (g.e x).2 = (g.q : F) * c := by sorry
