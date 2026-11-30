-- Prove2me | Theorems.hex_15.hex_5f.Thm_Formalism_MainNotions_G_GLWeightTheory_propertySubmodule_binomial_stable
-- name    : Formalism.MainNotions.G.GLWeightTheory.propertySubmodule_binomial_stable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:42.90751+00:00
-- url     : https://prove2.me/theorems/155f2e47-386a-57d5-a94f-df9df49dfef8
-- title:
--   GLWeight Theory: property Submodule binomial stable
-- statement:
--   The GLWeight Theory construction uses the property Submodule binomial stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PropertySubmoduleWeightEntryComponent.lean#L99-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PropertySubmoduleWeightEntryComponent.lean#L99-L121

import Definitions.hex_59.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LaurentCoefficientsMemProperty
import Definitions.hex_83.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PropertySubmoduleWeightEntryComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι) (j : Fin n)
  (Pr : ℤ → Prop)

theorem Formalism.MainNotions.G.GLWeightTheory.propertySubmodule_binomial_stable (hTo : TorusActsThroughWeight) (a : Fin n) (k : ℕ) (y : MvPolynomial (ι × Fin n) R)
    (hy : y ∈ weightEntryPropertySubmodule LL S j Pr) : binomPol R LL S a k y ∈ weightEntryPropertySubmodule LL S j Pr := by sorry
