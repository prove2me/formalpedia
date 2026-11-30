-- Prove2me | Theorems.hex_25.hex_7a.Thm_Formalism_MainNotions_G_Joints_isoPol_glAct_eq
-- name    : Formalism.MainNotions.G.Joints.isoPol_glAct_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:36:40.863651+00:00
-- url     : https://prove2.me/theorems/257afcad-fca3-50dc-8e33-6ffad127e6ce
-- title:
--   Joints: iso Pol gl Act eq
-- statement:
--   The Joints construction uses the iso Pol gl Act eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2192-L2199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2192-L2199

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

theorem Formalism.MainNotions.G.Joints.isoPol_glAct_eq (LL : Letters ι) (S : Set ι) (a b : Fin r) (G : MvPolynomial (ι × Fin r) K) :
    glAct K LL S a b G =
      ∑ l : ι, if l ∈ S then (if LL.vec l then X (l, a) * pderiv (l, b) G else -(X (l, b) * pderiv (l, a) G))
        else 0 := by sorry
