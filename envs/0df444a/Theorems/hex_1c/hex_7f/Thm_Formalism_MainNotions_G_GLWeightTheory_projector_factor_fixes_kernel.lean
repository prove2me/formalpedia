-- Prove2me | Theorems.hex_1c.hex_7f.Thm_Formalism_MainNotions_G_GLWeightTheory_projector_factor_fixes_kernel
-- name    : Formalism.MainNotions.G.GLWeightTheory.projector_factor_fixes_kernel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:43.175554+00:00
-- url     : https://prove2.me/theorems/1c7f4355-a8d6-5c50-a25d-050dbc4508fe
-- title:
--   GLWeight Theory: projector factor fixes kernel
-- statement:
--   The GLWeight Theory construction uses the projector factor fixes kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L62-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FiltrationAdjointStable.lean#L62-L71

import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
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

theorem Formalism.MainNotions.G.GLWeightTheory.projector_factor_fixes_kernel (E : GLOps n K V) (mu : Fin n → ℤ) (a b : Fin n) (T : ℕ) (x : V) (h : E a b x = 0) :
    ppFac E mu a b T x = x := by sorry
