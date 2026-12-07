-- Prove2me | Theorems.hex_0e.hex_43.Thm_GlobalTheory_CompanionTheory_ThetaUniq_exists_rat_modulation
-- name    : GlobalTheory.CompanionTheory.ThetaUniq.exists_rat_modulation
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:57:59.857485+00:00
-- url     : https://prove2.me/theorems/0e43e573-8771-5ddd-805a-587480f8c880
-- title:
--   Theta Uniq: exists rat modulation
-- statement:
--   The Theta Uniq construction uses the exists rat modulation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/AdelicCharacterRationalDual.lean#L176-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/AdelicCharacterRationalDual.lean#L176-L242

import Mathlib
import Definitions.hex_26.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualImports
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory Complex
open scoped Real TensorProduct Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUniq

theorem GlobalTheory.CompanionTheory.ThetaUniq.exists_rat_modulation : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ), Continuous ψ → ψ ≠ 1 → (∀ x, ‖ψ x‖ = 1) → (∀ a : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) a) = 1) → ∀ (N : ℕ), 0 < N → ∀ φ : mixedEmbedding.mixedSpace F →ₗ[ℝ] ℝ, (∀ a : 𝓞 F, ∃ k : ℤ, φ (N • mixedEmbedding F (a : F)) = k) → ∃ y : F, ∀ x : AdeleRing (𝓞 F) F, (∃ u : FiniteAdeleRing (𝓞 F) F, (∀ v, u v ∈ v.adicCompletionIntegers F) ∧ x.2 = N • u) → ψ (x * algebraMap F (AdeleRing (𝓞 F) F) y) = cexp (2 * π * I * (φ (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) : ℝ)) := by sorry
