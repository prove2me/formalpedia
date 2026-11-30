-- Prove2me | Theorems.hex_3d.hex_2e.Thm_Formalism_MainNotions_G_GLWeightTheory_integral_operator_pow_shifts_weight
-- name    : Formalism.MainNotions.G.GLWeightTheory.integral_operator_pow_shifts_weight
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:22:06.038574+00:00
-- url     : https://prove2.me/theorems/3d2ea5a6-cae4-5f96-83e3-15495bb58b2b
-- title:
--   GLWeight Theory: integral operator pow shifts weight
-- statement:
--   The GLWeight Theory construction uses the integral operator pow shifts weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntriesBetweenExtremeHighest.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntriesBetweenExtremeHighest.lean#L22-L31

import Definitions.hex_af.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_TraceProjectionIsInvProj
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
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

theorem Formalism.MainNotions.G.GLWeightTheory.integral_operator_pow_shifts_weight {E : GLOps n (KK O) V} (hE : IsGLRep E) {nu : Fin n → ℤ} {x : V} (hx : x ∈ weightSp E nu)
    (a c : Fin n) (j : ℕ) : ((E a c) ^ j) x ∈ weightSp E (nu + (j : ℤ) • rootW a c) := by sorry
