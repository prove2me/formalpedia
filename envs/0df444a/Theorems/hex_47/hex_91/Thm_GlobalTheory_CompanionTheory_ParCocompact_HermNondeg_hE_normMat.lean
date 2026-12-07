-- Prove2me | Theorems.hex_47.hex_91.Thm_GlobalTheory_CompanionTheory_ParCocompact_HermNondeg_hE_normMat
-- name    : GlobalTheory.CompanionTheory.ParCocompact.HermNondeg.hE_normMat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:31:27.610603+00:00
-- url     : https://prove2.me/theorems/4791d20c-b9f5-50f5-a21a-a61d54c50c8b
-- title:
--   Herm Nondeg: h E norm Mat
-- statement:
--   The Herm Nondeg construction uses the h E norm Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianFamilyAnisotropicJoint.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianFamilyAnisotropicJoint.lean#L19-L25

import Mathlib
import Definitions.hex_3e.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipMinSubsetMinParOne
import Definitions.hex_b3.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianFamilyAnisotropicJoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.ParCocompact
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParCocompact GlobalTheory.CompanionTheory.ParCocompact.HermNondeg
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.ParCocompact.HermNondeg.hE_normMat (σ : E →ₐ[F] E) {n : ℕ} (l ξ : Fin n → E) :
    hE σ (normMat σ l) ξ ξ = σ (l ⬝ᵥ ξ) * (l ⬝ᵥ ξ) := by sorry
