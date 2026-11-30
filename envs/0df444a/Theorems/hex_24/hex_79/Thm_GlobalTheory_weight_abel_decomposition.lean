-- Prove2me | Theorems.hex_24.hex_79.Thm_GlobalTheory_weight_abel_decomposition
-- name    : GlobalTheory.weight_abel_decomposition
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:45:20.051803+00:00
-- url     : https://prove2.me/theorems/2479005b-8b47-5a29-9825-dad7ce0b083e
-- title:
--   Global Theory: weight abel decomposition
-- statement:
--   The Global Theory construction uses the weight abel decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbelDecomposition.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbelDecomposition.lean#L54-L62

import Mathlib
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbelDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory

theorem GlobalTheory.weight_abel_decomposition :
    ∀ (N j : ℕ) (lam x : ℕ → ℝ), 1 ≤ j → j < N → -(∑ i ∈ Finset.Icc 1 N, lam i * x i) = (∑ i ∈ Finset.Ico 1 j, (lam i - lam (i + 1)) * -(∑ l ∈ Finset.Icc 1 i, x l)) + (lam j - lam (j + 1)) * -(∑ l ∈ Finset.Icc 1 j, x l) + (∑ i ∈ Finset.Ioo j N, (lam i - lam (i + 1)) * ∑ l ∈ Finset.Icc (i + 1) N, x l) - lam (j + 1) * ∑ l ∈ Finset.Icc 1 N, x l := by sorry
