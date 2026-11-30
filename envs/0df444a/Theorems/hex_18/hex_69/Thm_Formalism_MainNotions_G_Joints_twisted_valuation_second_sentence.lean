-- Prove2me | Theorems.hex_18.hex_69.Thm_Formalism_MainNotions_G_Joints_twisted_valuation_second_sentence
-- name    : Formalism.MainNotions.G.Joints.twisted_valuation_second_sentence
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:37:27.749761+00:00
-- url     : https://prove2.me/theorems/1869ed3b-6741-4a57-b10a-4cd47f8149e5
-- title:
--   Joints: twisted valuation second sentence
-- statement:
--   The Joints construction uses the twisted valuation second sentence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1161-L1162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1161-L1162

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

theorem Formalism.MainNotions.G.Joints.twisted_valuation_second_sentence (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.PlaneGramData.adm2b D := by sorry
