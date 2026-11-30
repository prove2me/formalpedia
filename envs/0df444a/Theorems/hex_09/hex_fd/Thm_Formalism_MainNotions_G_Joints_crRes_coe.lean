-- Prove2me | Theorems.hex_09.hex_fd.Thm_Formalism_MainNotions_G_Joints_crRes_coe
-- name    : Formalism.MainNotions.G.Joints.crRes_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:33:11.596603+00:00
-- url     : https://prove2.me/theorems/09fd1e20-1f49-5c05-be2f-805f00a7ad54
-- title:
--   Joints: cr Res coe
-- statement:
--   The Joints construction uses the cr Res coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2111-L2112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2111-L2112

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
variable {n : ℕ} {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.Joints.crRes_coe (E : GLOps n K V) (P : Submodule K V) (hP : Stab E P) (a b : Fin n) (x : P) :
    ((crRes E P hP a b x : P) : V) = E a b (x : V) := by sorry
