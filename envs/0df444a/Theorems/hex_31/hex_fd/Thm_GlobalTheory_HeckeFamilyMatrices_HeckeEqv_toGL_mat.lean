-- Prove2me | Theorems.hex_31.hex_fd.Thm_GlobalTheory_HeckeFamilyMatrices_HeckeEqv_toGL_mat
-- name    : GlobalTheory.HeckeFamilyMatrices.HeckeEqv.toGL_mat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:26.634565+00:00
-- url     : https://prove2.me/theorems/31fd6b73-42b1-50c1-822f-d352e730f58a
-- title:
--   Hecke Eqv: to GL mat
-- statement:
--   The Hecke Eqv construction uses the to GL mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PeriodMapEquivariant.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PeriodMapEquivariant.lean#L25-L28

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_ae.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralChangeOfVariablesIntMatrixSlashStatement
import Definitions.hex_5b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionMatrixMulStatement
import Definitions.hex_5f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromIFinsetSumStatement
import Definitions.hex_2e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesRightMulPermutesCosetsStatement
import Definitions.hex_40.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlRepresentativesRightMulPermStatement
import Definitions.hex_60.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixNormalizesGammaOneGammaZeroLevelStatement
import Definitions.hex_90.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeriodMapEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HeckeEqv

theorem GlobalTheory.HeckeFamilyMatrices.HeckeEqv.toGL_mat (γ : SL(2, ℤ)) : toGL (mat γ) = Matrix.SpecialLinearGroup.mapGL ℝ γ := by sorry
