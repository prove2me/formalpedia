-- Prove2me | Theorems.hex_31.hex_59.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_dvd_col_mul
-- name    : GlobalTheory.HeckeFamilyMatrices.EisT.dvd_col_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:06:57.88041+00:00
-- url     : https://prove2.me/theorems/315983f5-a525-5423-a345-11e976d6a7da
-- title:
--   Eis T: dvd col mul
-- statement:
--   The Eis T construction uses the dvd col mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TendstoSlashValueAtInfty.lean#L70-L73

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise

theorem GlobalTheory.HeckeFamilyMatrices.EisT.dvd_col_mul (n : ℤ) (C A : Matrix (Fin 2) (Fin 2) ℤ) (h : n ∣ A 0 0 ∧ n ∣ A 1 0) :
    n ∣ (C * A) 0 0 ∧ n ∣ (C * A) 1 0 := by sorry
