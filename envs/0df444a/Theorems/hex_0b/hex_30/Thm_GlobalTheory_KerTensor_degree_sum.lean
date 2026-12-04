-- Prove2me | Theorems.hex_0b.hex_30.Thm_GlobalTheory_KerTensor_degree_sum
-- name    : GlobalTheory.KerTensor.degree_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:25:21.701822+00:00
-- url     : https://prove2.me/theorems/0b30af5b-3953-5a8c-bde3-444c3aff7a98
-- title:
--   Ker Tensor: degree sum
-- statement:
--   The Ker Tensor construction uses the degree sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerTensor.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerTensor.lean#L49-L52

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_32.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerTensor

theorem GlobalTheory.KerTensor.degree_sum {σ τ : Type} [Fintype σ] [Fintype τ] (γ : σ ⊕ τ →₀ ℕ) :
    γ.degree = (Finsupp.equivFunOnFinite.symm fun i => γ (Sum.inl i) : σ →₀ ℕ).degree +
      (Finsupp.equivFunOnFinite.symm fun j => γ (Sum.inr j) : τ →₀ ℕ).degree := by sorry
