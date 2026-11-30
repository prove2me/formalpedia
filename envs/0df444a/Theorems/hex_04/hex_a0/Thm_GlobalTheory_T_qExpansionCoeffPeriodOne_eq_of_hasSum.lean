-- Prove2me | Theorems.hex_04.hex_a0.Thm_GlobalTheory_T_qExpansionCoeffPeriodOne_eq_of_hasSum
-- name    : GlobalTheory.T.qExpansionCoeffPeriodOne_eq_of_hasSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:17:55.029071+00:00
-- url     : https://prove2.me/theorems/04a06f08-1bf5-5866-b81d-56e6719a4f4b
-- title:
--   T: q Expansion Coeff Period One eq of has Sum
-- statement:
--   The T construction uses the q Expansion Coeff Period One eq of has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionCoeffPeriodOneEqOfHasSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionCoeffPeriodOneEqOfHasSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffPeriodOneEqOfHasSum
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffPeriodOneEqOfHasSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.qExpansionCoeffPeriodOne_eq_of_hasSum : ∀ (f : ℍ → ℂ) (a : ℕ → ℂ), (∀ τ : ℍ, HasSum (fun m => a m • Function.Periodic.qParam 1 τ ^ m) (f τ)) → ∀ n, GlobalTheory.Hk.coef f n = a n := by sorry
