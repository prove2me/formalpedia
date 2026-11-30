-- Prove2me | Theorems.hex_26.hex_dd.Thm_Formalism_MainNotions_G_Joints_isoH_wt_apply
-- name    : Formalism.MainNotions.G.Joints.isoH_wt_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:43.793743+00:00
-- url     : https://prove2.me/theorems/26dd98d5-d1aa-54f1-9121-8945814cebbd
-- title:
--   Joints: iso H wt apply
-- statement:
--   The Joints construction uses the iso H wt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2031-L2037
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2031-L2037

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.Joints.isoH_wt_apply (E : GLOps n K V) (mu : Fin n → ℤ) (x : V) (hx : x ∈ weightSp E mu) (a : Fin n) :
    E a a x = (mu a : K) • x := by sorry
