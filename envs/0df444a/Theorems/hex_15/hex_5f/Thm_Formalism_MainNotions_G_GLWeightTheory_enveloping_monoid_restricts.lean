-- Prove2me | Theorems.hex_15.hex_5f.Thm_Formalism_MainNotions_G_GLWeightTheory_enveloping_monoid_restricts
-- name    : Formalism.MainNotions.G.GLWeightTheory.enveloping_monoid_restricts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:28.371213+00:00
-- url     : https://prove2.me/theorems/155f5303-eb7d-5f01-b45c-e4b0d20e3b46
-- title:
--   GLWeight Theory: enveloping monoid restricts
-- statement:
--   The GLWeight Theory construction uses the enveloping monoid restricts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralEnvelopingPreservesLattice.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralEnvelopingPreservesLattice.lean#L66-L76

import Definitions.hex_18.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EnvelopingMonoidPreservesStable
import Definitions.hex_b8.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralEnvelopingPreservesLattice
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.enveloping_monoid_restricts (E : GLOps n K V) (W : Submodule K V) (hW : ∀ a b, ∀ z ∈ W, E a b z ∈ W)
    (u' : Module.End K V) (hu : u' ∈ Umon E) : ∃ u ∈ Umon (restrictOperators E W hW), IsRestrictionOfAlt W u u' := by sorry
