-- Prove2me | Theorems.hex_40.hex_b8.Thm_Formalism_MainNotions_G_Joints_isoPol_weights_top
-- name    : Formalism.MainNotions.G.Joints.isoPol_weights_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:51:27.390007+00:00
-- url     : https://prove2.me/theorems/40b8097d-fdfb-481d-923d-87b10a93d67e
-- title:
--   Joints: iso Pol weights top
-- statement:
--   The Joints construction uses the iso Pol weights top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2305-L2311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2305-L2311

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {r : ℕ}

theorem Formalism.MainNotions.G.Joints.isoPol_weights_top (LL : Letters ι) (S : Set ι) :
    (⨆ mu : Fin r → ℤ, weightSp (glOps K r LL S) mu) = ⊤ := by sorry
