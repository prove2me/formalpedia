-- Prove2me | Theorems.hex_27.hex_7d.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_difference_le_ell
-- name    : Formalism.MainNotions.G.GLWeightTheory.weight_difference_le_ell
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:43:48.714216+00:00
-- url     : https://prove2.me/theorems/277db6df-4d72-5316-b3fb-2bf270b9e6ff
-- title:
--   GLWeight Theory: weight difference le ell
-- statement:
--   The GLWeight Theory construction uses the weight difference le ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightMemWeightsOfNeZero.lean#L26-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightMemWeightsOfNeZero.lean#L26-L126

import Definitions.hex_1d.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LatticeTheoremOfAdmitted
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
import Definitions.hex_1f.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantDenominatorLinftyBound
import Definitions.hex_46.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightMemWeightsOfNeZero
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
variable {n : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.weight_difference_le_ell [CharZero (KK O)] [FiniteDimensional (KK O) V] {E : GLOps n (KK O) V} (hE : IsGLRep E)
    {nu : Fin n → ℤ} {x : V} (hx : x ∈ weightSp E nu) (h0 : x ≠ 0) (a c : Fin n) :
    nu a - nu c ≤ (ellOf E ⊤ : ℤ) := by sorry
