-- Prove2me | Theorems.hex_1d.hex_14.Thm_Formalism_MainNotions_G_Joints_genSub_le_isoSub
-- name    : Formalism.MainNotions.G.Joints.genSub_le_isoSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:44:22.699157+00:00
-- url     : https://prove2.me/theorems/1d143d82-e5ab-5d87-ab28-5b887ae2b015
-- title:
--   Joints: gen Sub le iso Sub
-- statement:
--   The Joints construction uses the gen Sub le iso Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1951-L1956
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1951-L1956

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

theorem Formalism.MainNotions.G.Joints.genSub_le_isoSub (E : GLOps n K V) (mu : Fin n → ℤ) (v : V) (hv : IsHWV E mu v) :
    genSub E v ≤ isoSub E mu := by sorry
