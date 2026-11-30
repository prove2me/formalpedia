-- Prove2me | Theorems.hex_07.hex_61.Thm_Formalism_MainNotions_G_Joints_isoSub_stab
-- name    : Formalism.MainNotions.G.Joints.isoSub_stab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:12:29.67712+00:00
-- url     : https://prove2.me/theorems/07612314-37f7-448f-b817-c01bb8fe8128
-- title:
--   Joints: iso Sub stab
-- statement:
--   The Joints construction uses the iso Sub stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1940-L1949
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1940-L1949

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

theorem Formalism.MainNotions.G.Joints.isoSub_stab (E : GLOps n K V) (mu : Fin n → ℤ) : Stab E (isoSub E mu) := by sorry
