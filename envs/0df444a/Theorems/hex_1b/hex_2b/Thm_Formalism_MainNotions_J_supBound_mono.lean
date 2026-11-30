-- Prove2me | Theorems.hex_1b.hex_2b.Thm_Formalism_MainNotions_J_supBound_mono
-- name    : Formalism.MainNotions.J.supBound_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:27:06.966137+00:00
-- url     : https://prove2.me/theorems/1b2bd046-5607-58b7-aa42-0364a2748460
-- title:
--   J: sup Bound mono
-- statement:
--   The J construction uses the sup Bound mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L294-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLb.lean#L294-L302

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.J.supBound_mono {D : D7} {large₂ : SizeData₂ D} {X : DivX D} {Lc : placeRankTwoOne.Loc D X} {C C' : ℝ}
    (h : placeRankTwoOne.ThetaSupBound D large₂ X Lc C) (hC : C ≤ C') : placeRankTwoOne.ThetaSupBound D large₂ X Lc C' := by sorry
