-- Prove2me | Theorems.hex_31.hex_7a.Thm_Formalism_MainNotions_G_GLWeightTheory_lowering_word_span_operator_mem
-- name    : Formalism.MainNotions.G.GLWeightTheory.lowering_word_span_operator_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:37:31.125815+00:00
-- url     : https://prove2.me/theorems/317ad79b-f150-5653-9bce-4e395ec0bf33
-- title:
--   GLWeight Theory: lowering word span operator mem
-- statement:
--   The GLWeight Theory construction uses the lowering word span operator mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L155-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L155-L190

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.lowering_word_span_operator_mem {E : GLOps n K V} (hE : IsGLRep E) {mu : Fin n → ℤ} {v : V} (hv : IsHWV E mu v)
    {u : Module.End K V} (hu : u ∈ loweringWordMonoid E) : ∀ c d, E c d (u v) ∈ loweringWordSpan E v := by sorry
