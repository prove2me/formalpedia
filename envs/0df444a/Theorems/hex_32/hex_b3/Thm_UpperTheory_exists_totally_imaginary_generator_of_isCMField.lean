-- Prove2me | Theorems.hex_32.hex_b3.Thm_UpperTheory_exists_totally_imaginary_generator_of_isCMField
-- name    : UpperTheory.exists_totally_imaginary_generator_of_isCMField
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:41:51.406468+00:00
-- url     : https://prove2.me/theorems/32b3c243-c07e-50e2-8609-af9080afb684
-- title:
--   Upper Theory: exists totally imaginary generator of is CMField
-- statement:
--   The Upper Theory construction uses the exists totally imaginary generator of is CMField property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsTotallyImaginaryGeneratorOfIsCMField.lean#L52-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ExistsTotallyImaginaryGeneratorOfIsCMField.lean#L52-L150

import Definitions.hex_bb.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsRealSplitPrimitiveElementPadicFiniteExt
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.NumberField.CMField
import Definitions.hex_0e.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsCMOfConj
import Definitions.hex_28.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsTotallyImaginaryGeneratorOfIsCMField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc NumberField

theorem UpperTheory.exists_totally_imaginary_generator_of_isCMField :
    ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l), ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsCMField M) (f : M →+* Om l), IntermediateField.adjoin ℚ_[l] (Set.range f) = K.1 ∧ ∃ (δ : M) (d : ℚ_[l]), δ ≠ 0 ∧ f δ = algebraMap ℚ_[l] (Om l) d ∧ ∀ φ : M →+* ℂ, starRingEnd ℂ (φ δ) = -φ δ := by sorry
