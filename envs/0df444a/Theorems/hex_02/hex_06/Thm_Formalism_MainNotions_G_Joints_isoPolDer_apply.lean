-- Prove2me | Theorems.hex_02.hex_06.Thm_Formalism_MainNotions_G_Joints_isoPolDer_apply
-- name    : Formalism.MainNotions.G.Joints.isoPolDer_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:00.714563+00:00
-- url     : https://prove2.me/theorems/020674e4-3826-55b0-8c54-25bd384f76bb
-- title:
--   Joints: iso Pol Der apply
-- statement:
--   The Joints construction uses the iso Pol Der apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2214-L2220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2214-L2220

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

theorem Formalism.MainNotions.G.Joints.isoPolDer_apply (LL : Letters ι) (S : Set ι) (a b : Fin r) (F : MvPolynomial (ι × Fin r) K) :
    isoPolDer K LL S a b F = glAct K LL S a b F := by sorry
