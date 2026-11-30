-- Prove2me | Theorems.hex_23.hex_b8.Thm_Formalism_MainNotions_G_Joints_vK_pow_mul
-- name    : Formalism.MainNotions.G.Joints.vK_pow_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:11:59.246051+00:00
-- url     : https://prove2.me/theorems/23b8fb88-275c-5183-94cc-0b86ca855c64
-- title:
--   Joints: v K pow mul
-- statement:
--   The Joints construction uses the v K pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L77-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L77-L100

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

theorem Formalism.MainNotions.G.Joints.vK_pow_mul {p : ℕ} (S : UniformizedDVR p O) (D : ℕ) (x : KK O) :
    vK p ((p : KK O) ^ D * x) = ((D : ℚ) : WithTop ℚ) + vK p x := by sorry
