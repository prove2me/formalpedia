-- Prove2me | Theorems.hex_00.hex_b2.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_zero_killed_by_operators
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypic_zero_killed_by_operators
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:03:40.72258+00:00
-- url     : https://prove2.me/theorems/00b249ca-cdba-5bf0-98a8-e361592ca889
-- title:
--   GLWeight Theory: isotypic zero killed by operators
-- statement:
--   The GLWeight Theory construction uses the isotypic zero killed by operators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L236-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L236-L262

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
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

theorem Formalism.MainNotions.G.GLWeightTheory.isotypic_zero_killed_by_operators {n : ℕ} {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (E : GLOps n K V) (hE : IsGLRep E) (x : V) (hx : x ∈ isoSub E 0) (a b : Fin n) : E a b x = 0 := by sorry
