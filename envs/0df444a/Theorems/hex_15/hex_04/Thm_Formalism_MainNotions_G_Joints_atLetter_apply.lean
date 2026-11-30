-- Prove2me | Theorems.hex_15.hex_04.Thm_Formalism_MainNotions_G_Joints_atLetter_apply
-- name    : Formalism.MainNotions.G.Joints.atLetter_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:27:11.454242+00:00
-- url     : https://prove2.me/theorems/15044e8a-1dcc-4e73-b408-5254c0c82aa1
-- title:
--   Joints: at Letter apply
-- statement:
--   The Joints construction uses the at Letter apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L322-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L322-L325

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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.atLetter_apply {r : ℕ} (e : Fin r → ℕ) (a : Fin r) : atLetter () e ((), a) = e a := by sorry
