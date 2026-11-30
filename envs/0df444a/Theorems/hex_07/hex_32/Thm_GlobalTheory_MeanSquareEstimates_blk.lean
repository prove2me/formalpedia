-- Prove2me | Theorems.hex_07.hex_32.Thm_GlobalTheory_MeanSquareEstimates_blk
-- name    : GlobalTheory.MeanSquareEstimates.blk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:37:16.606225+00:00
-- url     : https://prove2.me/theorems/073218bd-c6e7-459f-9081-0f26380e9b4b
-- title:
--   Mean Square Estimates: blk
-- statement:
--   The Mean Square Estimates construction uses the blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinMeanSquareCuspForm.lean#L53-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RankinMeanSquareCuspForm.lean#L53-L115

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_33.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumParsevalQExpansionHorizontalLineStatement
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinMeanSquareCuspForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.MeanSquareEstimates

theorem GlobalTheory.MeanSquareEstimates.blk (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (a0 : a 0 = 0) (k : ℕ) (D : ℝ)
    (hD : ∀ t : ℝ, 0 < t → ∀ N : ℕ, ∑ n ∈ Finset.range N, a n * Real.exp (-(n : ℝ) * t) ≤ D / t ^ k)
    (s : ℝ) (hs : 0 < s) (N : ℕ) :
    ∑ n ∈ Finset.range N, a n / (n : ℝ) ^ ((k : ℝ) + s) ≤ Real.exp 2 * D / (1 - (2 : ℝ) ^ (-s)) := by sorry
