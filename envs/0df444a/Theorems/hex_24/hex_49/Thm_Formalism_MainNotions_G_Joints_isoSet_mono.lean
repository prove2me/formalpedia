-- Prove2me | Theorems.hex_24.hex_49.Thm_Formalism_MainNotions_G_Joints_isoSet_mono
-- name    : Formalism.MainNotions.G.Joints.isoSet_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:46:24.769914+00:00
-- url     : https://prove2.me/theorems/2449284d-3e3a-53eb-a43c-7a6b63725c65
-- title:
--   Joints: iso Set mono
-- statement:
--   The Joints construction uses the iso Set mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2421-L2423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2421-L2423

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.G.Joints.isoSet_mono (Om : Set (Fin n → ℤ)) {P P' : Submodule K V} (h : P ≤ P') : isoSet E Om P ⊆ isoSet E Om P' := by sorry
