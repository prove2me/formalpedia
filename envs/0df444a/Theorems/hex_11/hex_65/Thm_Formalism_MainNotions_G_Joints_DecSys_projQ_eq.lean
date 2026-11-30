-- Prove2me | Theorems.hex_11.hex_65.Thm_Formalism_MainNotions_G_Joints_DecSys_projQ_eq
-- name    : Formalism.MainNotions.G.Joints.DecSys.projQ_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:27:29.729569+00:00
-- url     : https://prove2.me/theorems/1165cd79-c5f9-497b-a249-3e1bc3b0bcfa
-- title:
--   Dec Sys: proj Q eq
-- statement:
--   The Dec Sys construction uses the proj Q eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1242-L1246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1242-L1246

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
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {W : I → Submodule K V} {e : I → Module.End K V}

theorem Formalism.MainNotions.G.Joints.DecSys.projQ_eq (h : DecSys W e) (Q : I → Prop) [DecidablePred Q] {x : V} {T : Finset I}
    (hT : x = ∑ mu ∈ T, e mu x) : h.projQ Q x = ∑ mu ∈ T.filter Q, e mu x := by sorry
