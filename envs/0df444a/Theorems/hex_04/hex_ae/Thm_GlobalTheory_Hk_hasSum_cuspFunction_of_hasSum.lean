-- Prove2me | Theorems.hex_04.hex_ae.Thm_GlobalTheory_Hk_hasSum_cuspFunction_of_hasSum
-- name    : GlobalTheory.Hk.hasSum_cuspFunction_of_hasSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:06:45.224077+00:00
-- url     : https://prove2.me/theorems/04ae7fab-9f5f-5b63-aa05-30f7c212e090
-- title:
--   Hk: has Sum cusp Function of has Sum
-- statement:
--   The Hk construction uses the has Sum cusp Function of has Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionCoeffPeriodOneEqOfHasSum.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QExpansionCoeffPeriodOneEqOfHasSum.lean#L9-L21

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionCoeffPeriodOneEqOfHasSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory Filter Topology
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk

theorem GlobalTheory.Hk.hasSum_cuspFunction_of_hasSum {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hs : ∀ τ : ℍ, HasSum (fun m => a m • Function.Periodic.qParam 1 τ ^ m) (f τ))
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    HasSum (fun m => a m • q ^ m) (cuspFunction 1 f q) := by sorry
