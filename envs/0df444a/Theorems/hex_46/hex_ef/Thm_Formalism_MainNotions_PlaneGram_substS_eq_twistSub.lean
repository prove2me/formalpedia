-- Prove2me | Theorems.hex_46.hex_ef.Thm_Formalism_MainNotions_PlaneGram_substS_eq_twistSub
-- name    : Formalism.MainNotions.PlaneGram.substS_eq_twistSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:23:29.026732+00:00
-- url     : https://prove2.me/theorems/46effc46-cbb5-5c82-93fc-529161bc8a85
-- title:
--   Plane Gram: subst S eq twist Sub
-- statement:
--   The Plane Gram construction uses the subst S eq twist Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrBase.lean#L159-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrBase.lean#L159-L171

import Definitions.hex_87.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_LiftBoundOfHypotheses
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K]

theorem Formalism.MainNotions.PlaneGram.substS_eq_twistSub {L : Type} [DecidableEq L] {r : ℕ} [NeZero r] (sg : L → Bool) (S : Finset L) :
    substS (lauι K r) sg S (hMat K r) (hInvT K r) =
      Formalism.MainNotions.G.twistSub (⟨sg⟩ : Formalism.MainNotions.G.Letters L) (↑S : Set L) (Formalism.MainNotions.G.lastIdx r) := by sorry
