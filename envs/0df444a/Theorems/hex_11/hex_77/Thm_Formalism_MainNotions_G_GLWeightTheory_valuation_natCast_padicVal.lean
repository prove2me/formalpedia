-- Prove2me | Theorems.hex_11.hex_77.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_natCast_padicVal
-- name    : Formalism.MainNotions.G.GLWeightTheory.valuation_natCast_padicVal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:06:51.459233+00:00
-- url     : https://prove2.me/theorems/11775b92-8222-48b2-bed4-313c8757027c
-- title:
--   GLWeight Theory: valuation nat Cast padic Val
-- statement:
--   The GLWeight Theory construction uses the valuation nat Cast padic Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L220-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ValuationNonnegIffIntegral.lean#L220-L240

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

theorem Formalism.MainNotions.G.GLWeightTheory.valuation_natCast_padicVal {p : ℕ} (hp : p.Prime) (S : UniformizedDVR p O) (m : ℕ) (hm : m ≠ 0) :
    vK p (m : KK O) = ((padicValNat p m : ℚ) : WithTop ℚ) := by sorry
