-- Prove2me | Theorems.hex_1c.hex_d8.Thm_GlobalTheory_T_annihilator_spanned_by_weight_vectors
-- name    : GlobalTheory.T.annihilator_spanned_by_weight_vectors
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:08:54.450128+00:00
-- url     : https://prove2.me/theorems/1cd843fc-521b-517e-b214-b2f83244cb23
-- title:
--   T: annihilator spanned by weight vectors
-- statement:
--   The T construction uses the annihilator spanned by weight vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnnihilatorSpannedByWeightVectorsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AnnihilatorSpannedByWeightVectorsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_39.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorSpannedByWeightVectors
import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_05.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorSpannedByWeightVectorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Automorphic.HarishChandra GlobalTheory.CompanionTheory.PresRho
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.annihilator_spanned_by_weight_vectors : ∀ {n : ℕ} {A : Type} [AddCommGroup A] [Module ℂ A] (φ : U n →ₐ[ℂ] Module.End ℂ A) (t : A), (∀ k, φ (e (k, k)) t = rhoVec n k • t) → ∀ x : U n, φ x t = 0 → x ∈ Submodule.span ℂ {y : U n | ∃ μ : Fin n → ℤ, IsAdW μ y ∧ φ y t = 0} := by sorry
