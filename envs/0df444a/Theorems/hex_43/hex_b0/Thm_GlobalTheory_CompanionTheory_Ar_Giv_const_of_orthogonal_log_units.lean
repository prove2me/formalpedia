-- Prove2me | Theorems.hex_43.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_const_of_orthogonal_log_units
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.const_of_orthogonal_log_units
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:05:53.762916+00:00
-- url     : https://prove2.me/theorems/43b05b20-9741-4613-b7ff-f26ab1a6fcbf
-- title:
--   Giv: const of orthogonal log units
-- statement:
--   The Giv construction uses the const of orthogonal log units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/UnitLogOrthogonalWeightConstant.lean#L8-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/UnitLogOrthogonalWeightConstant.lean#L8-L73

import Mathlib
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_UnitLogOrthogonalWeightConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem

theorem GlobalTheory.CompanionTheory.Ar.Giv.const_of_orthogonal_log_units : ∀ (F : Type) [Field F] [NumberField F] (m : (F →+* ℂ) → ℝ),
    (∀ sg, m (ComplexEmbedding.conjugate sg) = m sg) →
    (∀ θ : (𝓞 F)ˣ, ∑ sg : F →+* ℂ, Real.log ‖sg ((θ : 𝓞 F) : F)‖ * m sg = 0) →
    ∀ sg sg', m sg = m sg' := by sorry
