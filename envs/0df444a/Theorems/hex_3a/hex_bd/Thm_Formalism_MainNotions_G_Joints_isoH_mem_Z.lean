-- Prove2me | Theorems.hex_3a.hex_bd.Thm_Formalism_MainNotions_G_Joints_isoH_mem_Z
-- name    : Formalism.MainNotions.G.Joints.isoH_mem_Z
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:43.615135+00:00
-- url     : https://prove2.me/theorems/3abdc3a3-8023-5f0f-b13a-7d65506065c9
-- title:
--   Joints: iso H mem Z
-- statement:
--   The Joints construction uses the iso H mem Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2025-L2026
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2025-L2026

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

theorem Formalism.MainNotions.G.Joints.isoH_mem_Z (E : GLOps n K V) (v : V) : v ∈ isoH_Z E v := by sorry
