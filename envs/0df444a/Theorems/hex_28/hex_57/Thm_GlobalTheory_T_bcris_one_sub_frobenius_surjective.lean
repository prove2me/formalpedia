-- Prove2me | Theorems.hex_28.hex_57.Thm_GlobalTheory_T_bcris_one_sub_frobenius_surjective
-- name    : GlobalTheory.T.bcris_one_sub_frobenius_surjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:24:14.703827+00:00
-- url     : https://prove2.me/theorems/28573b92-deb5-5ee9-8d09-c003fc7810c9
-- title:
--   T: bcris one sub frobenius surjective
-- statement:
--   The T construction uses the bcris one sub frobenius surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisOneSubFrobeniusSurjectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BcrisOneSubFrobeniusSurjectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisOneSubFrobeniusSurjective
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_c7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BcrisOneSubFrobeniusSurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bcris_one_sub_frobenius_surjective : ∀ (l : ℕ) [Fact l.Prime] (C : Core l), C.OneSubPhiOnto := by sorry
