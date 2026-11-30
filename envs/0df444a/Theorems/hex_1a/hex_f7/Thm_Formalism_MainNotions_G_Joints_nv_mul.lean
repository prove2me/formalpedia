-- Prove2me | Theorems.hex_1a.hex_f7.Thm_Formalism_MainNotions_G_Joints_nv_mul
-- name    : Formalism.MainNotions.G.Joints.nv_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:07:08.650454+00:00
-- url     : https://prove2.me/theorems/1af7e287-1ba0-4209-b8ec-c5a694fbf5e2
-- title:
--   Joints: nv mul
-- statement:
--   The Joints construction uses the nv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L13-L19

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
open Formalism.MainNotions.G MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.Joints.nv_mul {a b : O} (ha : a ≠ 0) (hb : b ≠ 0) : nv (a * b) = nv a + nv b := by sorry
