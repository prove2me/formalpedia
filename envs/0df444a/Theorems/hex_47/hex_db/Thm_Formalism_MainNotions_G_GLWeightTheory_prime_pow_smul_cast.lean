-- Prove2me | Theorems.hex_47.hex_db.Thm_Formalism_MainNotions_G_GLWeightTheory_prime_pow_smul_cast
-- name    : Formalism.MainNotions.G.GLWeightTheory.prime_pow_smul_cast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:30:54.004683+00:00
-- url     : https://prove2.me/theorems/47dbe0ef-ab44-5d61-9a97-d84cce2d2e9d
-- title:
--   GLWeight Theory: prime pow smul cast
-- statement:
--   The GLWeight Theory construction uses the prime pow smul cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectorLatticeScaling.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectorLatticeScaling.lean#L27-L29

import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
import Definitions.hex_40.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorLatticeScaling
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

theorem Formalism.MainNotions.G.GLWeightTheory.prime_pow_smul_cast {O : Type} [CommRing O] [IsDomain O] {σ : Type} (p k : ℕ) (y : MvPolynomial σ (KK O)) :
    ((p : O) ^ k) • y = ((p : KK O) ^ k) • y := by sorry
