-- Prove2me | Theorems.hex_2f.hex_62.Thm_Formalism_MainNotions_G_ExtremalProjector_projector_coeff_succ_level
-- name    : Formalism.MainNotions.G.ExtremalProjector.projector_coeff_succ_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:37.104372+00:00
-- url     : https://prove2.me/theorems/2f62c332-6125-47b0-9d07-795d8caf8705
-- title:
--   Extremal Projector: projector coeff succ level
-- statement:
--   The Extremal Projector construction uses the projector coeff succ level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorCoeffSuccIndex.lean#L53-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorCoeffSuccIndex.lean#L53-L69

import Definitions.hex_96.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_PfTrunc
import Definitions.hex_3c.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorCoeffSuccIndex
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
open scoped Nat
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable (K : Type*) [Field K] [CharZero K]

theorem Formalism.MainNotions.G.ExtremalProjector.projector_coeff_succ_level (c j : ℕ) : al K c j = al K (c + 1) j * ((c : K) + j + 1) / ((c : K) + 1) := by sorry
