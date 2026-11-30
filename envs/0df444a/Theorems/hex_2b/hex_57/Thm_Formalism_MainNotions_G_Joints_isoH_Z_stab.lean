-- Prove2me | Theorems.hex_2b.hex_57.Thm_Formalism_MainNotions_G_Joints_isoH_Z_stab
-- name    : Formalism.MainNotions.G.Joints.isoH_Z_stab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:17.409323+00:00
-- url     : https://prove2.me/theorems/2b57f291-be6e-5c12-80e9-0f96a39de66c
-- title:
--   Joints: iso H Z stab
-- statement:
--   The Joints construction uses the iso H Z stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2008-L2023
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2008-L2023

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

theorem Formalism.MainNotions.G.Joints.isoH_Z_stab (E : GLOps n K V) (h : GLRel E) (lam : Fin n → ℤ) (v : V) (hv : IsHWV E lam v) :
    Stab E (isoH_Z E v) := by sorry
