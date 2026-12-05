-- Prove2me | Theorems.hex_03.hex_dd.Thm_GlobalTheory_InertDifferentGen_exists_generator_different_of_isInertAt
-- name    : GlobalTheory.InertDifferentGen.exists_generator_different_of_isInertAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:10:24.959251+00:00
-- url     : https://prove2.me/theorems/03ddf472-900c-5879-858c-ac6a935ee318
-- title:
--   Inert Different Gen: exists generator different of is Inert At
-- statement:
--   The Inert Different Gen construction uses the exists generator different of is Inert At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseFieldGeneratorLocalDifferentInertPlace.lean#L46-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseFieldGeneratorLocalDifferentInertPlace.lean#L46-L79

import Mathlib
import Definitions.hex_c5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlace
import Definitions.hex_15.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseFieldGeneratorLocalDifferentInertPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.InertDifferentGen

theorem GlobalTheory.InertDifferentGen.exists_generator_different_of_isInertAt :
    ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}, Formalism.UG.IsInertAt F E v w →
  ∃ t : F, t ≠ 0 ∧ ∃ s₁ s₂ : E, w.valuation E s₁ = 1 ∧ w.valuation E s₂ = 1 ∧
    (∀ e : E, (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * e))) →
      s₁ * algebraMap F E t * e ∈ (algebraMap (𝓞 E) E).range) ∧
    (∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E ((o : E) * (s₂ * (algebraMap F E t)⁻¹)))) := by sorry
