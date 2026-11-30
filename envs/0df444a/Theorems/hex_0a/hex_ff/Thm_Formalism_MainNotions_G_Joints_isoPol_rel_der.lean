-- Prove2me | Theorems.hex_0a.hex_ff.Thm_Formalism_MainNotions_G_Joints_isoPol_rel_der
-- name    : Formalism.MainNotions.G.Joints.isoPol_rel_der
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:21.711404+00:00
-- url     : https://prove2.me/theorems/0aff01e2-54d8-5ea4-843b-19d20061066d
-- title:
--   Joints: iso Pol rel der
-- statement:
--   The Joints construction uses the iso Pol rel der property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2243-L2262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2243-L2262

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

theorem Formalism.MainNotions.G.Joints.isoPol_rel_der (LL : Letters ι) (S : Set ι) (a b c d : Fin r) :
    ⁅isoPolDer K LL S a b, isoPolDer K LL S c d⁆ =
      (if b = c then isoPolDer K LL S a d else 0) - (if d = a then isoPolDer K LL S c b else 0) := by sorry
