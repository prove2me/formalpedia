-- Prove2me | Theorems.hex_10.hex_f0.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_Low_sub
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_Low_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:29:43.842612+00:00
-- url     : https://prove2.me/theorems/10f05d22-5e2d-5841-8658-add082c02784
-- title:
--   GLWeight Theory: cr Low sub
-- statement:
--   The GLWeight Theory construction uses the cr Low sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicComponentLeLowerWeights.lean#L65-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicComponentLeLowerWeights.lean#L65-L65

import Definitions.hex_d2.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrCCommApply
import Definitions.hex_4e.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicComponentLeLowerWeights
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

theorem Formalism.MainNotions.G.GLWeightTheory.cr_Low_sub (lam : Fin n → ℤ) : cr_Low lam ⊆ weightsBelow lam := by sorry
