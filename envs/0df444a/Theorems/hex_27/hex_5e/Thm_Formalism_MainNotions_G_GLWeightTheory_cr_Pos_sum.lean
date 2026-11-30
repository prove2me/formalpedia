-- Prove2me | Theorems.hex_27.hex_5e.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_Pos_sum
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_Pos_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:40:21.677561+00:00
-- url     : https://prove2.me/theorems/275e23b3-17d6-45c2-9ea6-5292b7bf0f7e
-- title:
--   GLWeight Theory: cr Pos sum
-- statement:
--   The GLWeight Theory construction uses the cr Pos sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CrRootMem.lean#L62-L69

import Definitions.hex_38.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_V2repResIsGLRep
import Definitions.hex_1c.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrRootMem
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
variable {n : ℕ}

theorem Formalism.MainNotions.G.GLWeightTheory.cr_Pos_sum {β : Fin n → ℤ} (h : β ∈ cr_Pos n) : ∑ a, β a = 0 := by sorry
