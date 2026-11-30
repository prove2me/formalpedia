-- Prove2me | Theorems.hex_28.hex_6e.Thm_Formalism_MainNotions_G_symbolGeneratorData_span_mul_image_mem_span
-- name    : Formalism.MainNotions.G.symbolGeneratorData.span_mul_image_mem_span
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:46.458544+00:00
-- url     : https://prove2.me/theorems/286e9d77-cefc-56b9-8e32-e88271f1aebe
-- title:
--   symbol Generator Data: span mul image mem span
-- statement:
--   The symbol Generator Data construction uses the span mul image mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L117-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/CoeUntopDLeAlt.lean#L117-L134

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_c0.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_CoeUntopDLeAlt
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.symbolGeneratorData.span_mul_image_mem_span {O : Type} [CommRing O] {σ τ υ : Type} (f : MvPolynomial σ O →ₐ[O] MvPolynomial υ O)
    (h : MvPolynomial τ O →ₐ[O] MvPolynomial υ O) {ρ : Type} (e : MvPolynomial υ O →ₐ[O] MvPolynomial ρ O)
    (SA : Set (MvPolynomial σ O)) (SG : Set (MvPolynomial τ O)) (T : Set (MvPolynomial ρ O))
    (key : ∀ a ∈ SA, ∀ b ∈ SG, e (f a * h b) ∈ Submodule.span O T)
    {A : MvPolynomial σ O} (hA : A ∈ Submodule.span O SA) {G : MvPolynomial τ O} (hG : G ∈ Submodule.span O SG) :
    e (f A * h G) ∈ Submodule.span O T := by sorry
