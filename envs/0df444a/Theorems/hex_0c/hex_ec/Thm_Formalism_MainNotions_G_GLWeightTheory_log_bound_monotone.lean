-- Prove2me | Theorems.hex_0c.hex_ec.Thm_Formalism_MainNotions_G_GLWeightTheory_log_bound_monotone
-- name    : Formalism.MainNotions.G.GLWeightTheory.log_bound_monotone
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:58:35.422359+00:00
-- url     : https://prove2.me/theorems/0cecfccc-db5b-59bc-843f-8dc98604939c
-- title:
--   GLWeight Theory: log bound monotone
-- statement:
--   The GLWeight Theory construction uses the log bound monotone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CyclicSubmoduleIsSubrepresentation.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CyclicSubmoduleIsSubrepresentation.lean#L49-L51

import Definitions.hex_68.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_OperatorsKillInvariantProjection
import Definitions.hex_4f.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CyclicSubmoduleIsSubrepresentation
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

theorem Formalism.MainNotions.G.GLWeightTheory.log_bound_monotone (p n : ℕ) {k l : ℕ} (h : k ≤ l) : deF p n k ≤ deF p n l := by sorry
