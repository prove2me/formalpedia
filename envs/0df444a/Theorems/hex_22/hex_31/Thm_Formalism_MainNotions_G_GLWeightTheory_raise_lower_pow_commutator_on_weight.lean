-- Prove2me | Theorems.hex_22.hex_31.Thm_Formalism_MainNotions_G_GLWeightTheory_raise_lower_pow_commutator_on_weight
-- name    : Formalism.MainNotions.G.GLWeightTheory.raise_lower_pow_commutator_on_weight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:41.635138+00:00
-- url     : https://prove2.me/theorems/2231e6a2-d601-541d-a1c9-538ef33a3ff1
-- title:
--   GLWeight Theory: raise lower pow commutator on weight
-- statement:
--   The GLWeight Theory construction uses the raise lower pow commutator on weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/RaiseLowerPowCommutatorOnWeight.lean#L40-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/RaiseLowerPowCommutatorOnWeight.lean#L40-L66

import Definitions.hex_8d.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HeisenbergDividedPowerExpansion
import Definitions.hex_9f.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_RaiseLowerPowCommutatorOnWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.raise_lower_pow_commutator_on_weight {E : GLOps n (KK O) V} (hE : IsGLRep E) {a b : Fin n} (hab : a ≠ b) {mu : Fin n → ℤ} {z : V}
    (hz : z ∈ weightSp E mu) (r : ℕ) :
    E a b (((E b a) ^ r) z) = ((E b a) ^ r) (E a b z) +
      ((r : KK O) * ((((mu a - mu b : ℤ)) : KK O) - r + 1)) • ((E b a) ^ (r - 1)) z := by sorry
