-- Prove2me | Theorems.hex_29.hex_3b.Thm_Formalism_MainNotions_G_Joints_isoSub_le_span
-- name    : Formalism.MainNotions.G.Joints.isoSub_le_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:46:25.980747+00:00
-- url     : https://prove2.me/theorems/293bb6c5-5e13-559d-bf94-c430c19e61f9
-- title:
--   Joints: iso Sub le span
-- statement:
--   The Joints construction uses the iso Sub le span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2425-L2429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2425-L2429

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

theorem Formalism.MainNotions.G.Joints.isoSub_le_span (mu : Fin n → ℤ) (Om : Set (Fin n → ℤ)) (h : mu ∈ Om) :
    isoSub E mu ≤ Submodule.span K (isoSet E Om ⊤) := by sorry
