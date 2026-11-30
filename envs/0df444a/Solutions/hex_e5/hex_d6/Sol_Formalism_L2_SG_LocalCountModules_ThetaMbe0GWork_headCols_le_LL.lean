-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.headCols_le_LL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:26:44.708995+00:00
-- url     : https://prove2.me/submissions/76b469bb-c87d-47a6-9328-9f3ee973827f

import Definitions.hex_b1.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_LeadingMinorSecondProj
import Definitions.hex_a6.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstQuotientEqZeroIff
import Theorems.hex_06.hex_89.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_mem_headCols_iff
import Theorems.hex_4a.hex_26.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_llMap_of_last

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
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (hs : M.split = some g) (Z : M.Mat (r + 1)) (TT : M.R) {l : Fin (r + 1) → M.R}
    (hl : l ∈ headCols Z.Z) : l ∈ LL hs Z TT := by
  obtain ⟨w, hw, rfl⟩ := (mem_headCols_iff Z.Z l).1 hl
  exact ⟨w, llMap_of_last hs Z TT w hw⟩
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
