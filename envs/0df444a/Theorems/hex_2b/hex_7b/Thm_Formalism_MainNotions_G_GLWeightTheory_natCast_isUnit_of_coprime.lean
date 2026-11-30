-- Prove2me | Theorems.hex_2b.hex_7b.Thm_Formalism_MainNotions_G_GLWeightTheory_natCast_isUnit_of_coprime
-- name    : Formalism.MainNotions.G.GLWeightTheory.natCast_isUnit_of_coprime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:11:39.125911+00:00
-- url     : https://prove2.me/theorems/2b7b5860-f572-4b21-8f35-feb1e0bfa793
-- title:
--   GLWeight Theory: nat Cast is Unit of coprime
-- statement:
--   The GLWeight Theory construction uses the nat Cast is Unit of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L187-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L187-L201

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.GLWeightTheory.natCast_isUnit_of_coprime {p : ℕ} (hp : p.Prime) (S : UniformizedDVR p O) (n : ℕ) (hn : ¬ p ∣ n) :
    IsUnit (n : O) := by sorry
