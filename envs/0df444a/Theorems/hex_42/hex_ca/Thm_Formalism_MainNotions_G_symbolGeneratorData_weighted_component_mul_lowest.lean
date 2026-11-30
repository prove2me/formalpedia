-- Prove2me | Theorems.hex_42.hex_ca.Thm_Formalism_MainNotions_G_symbolGeneratorData_weighted_component_mul_lowest
-- name    : Formalism.MainNotions.G.symbolGeneratorData.weighted_component_mul_lowest
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:46.530328+00:00
-- url     : https://prove2.me/theorems/42cab811-5f33-54cf-8b3b-a858865f9edc
-- title:
--   symbol Generator Data: weighted component mul lowest
-- statement:
--   The symbol Generator Data construction uses the weighted component mul lowest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L15-L41

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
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
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R σ : Type*} [CommRing R] (wt : σ → ℕ)

theorem Formalism.MainNotions.G.symbolGeneratorData.weighted_component_mul_lowest {f g : MvPolynomial σ R} {a b : ℕ}
    (hf : ∀ m ∈ f.support, a ≤ Finsupp.weight wt m) (hg : ∀ m ∈ g.support, b ≤ Finsupp.weight wt m) :
    weightedHomogeneousComponent wt (a + b) (f * g) =
      weightedHomogeneousComponent wt a f * weightedHomogeneousComponent wt b g := by sorry
