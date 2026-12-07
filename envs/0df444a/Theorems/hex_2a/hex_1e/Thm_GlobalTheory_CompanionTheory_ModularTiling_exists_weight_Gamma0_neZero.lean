-- Prove2me | Theorems.hex_2a.hex_1e.Thm_GlobalTheory_CompanionTheory_ModularTiling_exists_weight_Gamma0_neZero
-- name    : GlobalTheory.CompanionTheory.ModularTiling.exists_weight_Gamma0_neZero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:49.309508+00:00
-- url     : https://prove2.me/theorems/2a1ec1eb-077c-5bd7-b389-67740bd6f0db
-- title:
--   Modular Tiling: exists weight Gamma0 ne Zero
-- statement:
--   The Modular Tiling construction uses the exists weight Gamma0 ne Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L201-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWeightGamma0NeZero.lean#L201-L205

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_02.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWeightGamma0NeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularGroup CongruenceSubgroup Complex
open scoped MatrixGroups Modular Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModularTiling
attribute [local instance] countableSL
variable (Γ : Subgroup SL(2, ℤ))
variable {Γ}

theorem GlobalTheory.CompanionTheory.ModularTiling.exists_weight_Gamma0_neZero (L : ℕ) [NeZero L] :
    ∃ (T : Finset SL(2, ℤ)) (β : ℍ → ℝ), Measurable β ∧ (∀ z, 0 ≤ β z) ∧ (∀ z, β z ≤ 1) ∧
      Function.support β ⊆ ⋃ σ ∈ T, σ • (𝒟 : Set ℍ) ∧
      ∀ z, HasSum (fun γ : Gamma0 L => β ((γ : SL(2, ℤ)) • z)) 2 := by sorry
