-- Prove2me | Theorems.hex_0b.hex_44.Thm_Formalism_MainNotions_G_Joints_vBB_pow_smul
-- name    : Formalism.MainNotions.G.Joints.vBB_pow_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:46:42.135831+00:00
-- url     : https://prove2.me/theorems/0b447150-db0f-5b26-b46d-f7ab354b384a
-- title:
--   Joints: v BB pow smul
-- statement:
--   The Joints construction uses the v BB pow smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L180-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L180-L196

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

theorem Formalism.MainNotions.G.Joints.vBB_pow_smul {p : ℕ} (S : UniformizedDVR p O) {σ : Type*} (D : ℕ) (G : MvPolynomial σ (KK O)) :
    vBB (O := O) p (((p : KK O) ^ D) • G) = ((D : ℚ) : WithTop ℚ) + vBB (O := O) p G := by sorry
