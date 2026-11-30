-- Prove2me | Theorems.hex_27.hex_de.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_weight_dominant_pair
-- name    : Formalism.MainNotions.G.GLWeightTheory.highest_weight_dominant_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:37:07.044273+00:00
-- url     : https://prove2.me/theorems/27de8a43-22e3-5806-9d19-63be1a71709e
-- title:
--   GLWeight Theory: highest weight dominant pair
-- statement:
--   The GLWeight Theory construction uses the highest weight dominant pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HighestWeightDominantHolds.lean#L13-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HighestWeightDominantHolds.lean#L13-L37

import Definitions.hex_e1.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalRep
import Definitions.hex_20.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightDominantHolds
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
attribute [local instance 100] LieRing.ofAssociativeRing

theorem Formalism.MainNotions.G.GLWeightTheory.highest_weight_dominant_pair {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {E : GLOps n K V} (hE : IsGLRep E) {lam : Fin n → ℤ} {v : V}
    (hv : IsHWV E lam v) {a b : Fin n} (hab : a < b) : lam b ≤ lam a := by sorry
