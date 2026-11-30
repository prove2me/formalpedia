-- Prove2me | Theorems.hex_1f.hex_ab.Thm_Formalism_MainNotions_G_Joints_genSub_le
-- name    : Formalism.MainNotions.G.Joints.genSub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:33:05.353833+00:00
-- url     : https://prove2.me/theorems/1fab34af-0ae6-57eb-9b75-a77f58dfdb37
-- title:
--   Joints: gen Sub le
-- statement:
--   The Joints construction uses the gen Sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1934-L1938
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1934-L1938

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

theorem Formalism.MainNotions.G.Joints.genSub_le (E : GLOps n K V) (v : V) (W : Submodule K V) (hW : Stab E W) (hv : v ∈ W) : genSub E v ≤ W := by sorry
