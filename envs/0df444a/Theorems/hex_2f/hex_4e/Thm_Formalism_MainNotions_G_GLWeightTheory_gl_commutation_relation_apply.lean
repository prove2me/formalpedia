-- Prove2me | Theorems.hex_2f.hex_4e.Thm_Formalism_MainNotions_G_GLWeightTheory_gl_commutation_relation_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.gl_commutation_relation_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:39:29.0565+00:00
-- url     : https://prove2.me/theorems/2f4ecb66-590c-5aec-9377-faf1c9f74716
-- title:
--   GLWeight Theory: gl commutation relation apply
-- statement:
--   The GLWeight Theory construction uses the gl commutation relation apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L97-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L97-L107

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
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

theorem Formalism.MainNotions.G.GLWeightTheory.gl_commutation_relation_apply {E : GLOps n K V} (hE : IsGLRep E) (a b c d : Fin n) (y : V) :
    E a b (E c d y) = E c d (E a b y) + (if b = c then E a d y else 0) - (if d = a then E c b y else 0) := by sorry
