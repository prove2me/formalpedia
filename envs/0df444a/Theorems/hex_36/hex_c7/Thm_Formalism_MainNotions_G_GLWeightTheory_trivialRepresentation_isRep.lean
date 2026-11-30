-- Prove2me | Theorems.hex_36.hex_c7.Thm_Formalism_MainNotions_G_GLWeightTheory_trivialRepresentation_isRep
-- name    : Formalism.MainNotions.G.GLWeightTheory.trivialRepresentation_isRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:00.222412+00:00
-- url     : https://prove2.me/theorems/36c7a5d3-d8ec-5e24-91f0-92b84c12bda1
-- title:
--   GLWeight Theory: trivial Representation is Rep
-- statement:
--   The GLWeight Theory construction uses the trivial Representation is Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SchurInvariantProjectionTrace.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/SchurInvariantProjectionTrace.lean#L54-L61

import Definitions.hex_d8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantInjectiveOfCyclic
import Definitions.hex_f0.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SchurInvariantProjectionTrace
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

theorem Formalism.MainNotions.G.GLWeightTheory.trivialRepresentation_isRep (n : ℕ) (K : Type) [Field K] : IsGLRep (trivialRepresentation n K) := by sorry
