-- Prove2me | Theorems.hex_1d.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_restriction_compat_one
-- name    : Formalism.MainNotions.G.GLWeightTheory.restriction_compat_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:41:45.562798+00:00
-- url     : https://prove2.me/theorems/1d3d0fee-4345-5962-abd1-7106d3410561
-- title:
--   GLWeight Theory: restriction compat one
-- statement:
--   The GLWeight Theory construction uses the restriction compat one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralEnvelopingPreservesLattice.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IntegralEnvelopingPreservesLattice.lean#L24-L24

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

theorem Formalism.MainNotions.G.GLWeightTheory.restriction_compat_one (W : Submodule K V) : IsRestrictionOfAlt W 1 1 := by sorry
