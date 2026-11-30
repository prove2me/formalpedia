-- Prove2me | Theorems.hex_06.hex_89.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_mem_headCols_iff
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.mem_headCols_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:08:45.105822+00:00
-- url     : https://prove2.me/theorems/06895816-2db5-524f-a31b-42fac70fa249
-- title:
--   Theta Mbe0 GWork: mem head Cols iff
-- statement:
--   The Theta Mbe0 GWork construction uses the mem head Cols iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/FirstQuotientEqZeroIff.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/DeterminantUnitTheta/FirstQuotientEqZeroIff.lean#L13-L31

import Definitions.hex_b1.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_LeadingMinorSecondProj
import Definitions.hex_a6.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstQuotientEqZeroIff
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

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.mem_headCols_iff (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) M.R) (l : Fin (r + 1) → M.R) :
    l ∈ headCols Z ↔ ∃ w : Fin (r + 1) → M.R, w (Fin.last r) = 0 ∧ Z.mulVec w = l := by sorry
