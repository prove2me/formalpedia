-- Prove2me | Theorems.hex_13.hex_36.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_second_hypothesis_of_lifting
-- name    : Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.second_hypothesis_of_lifting
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:10:59.290235+00:00
-- url     : https://prove2.me/theorems/1336150e-3db9-5726-8a17-2d2baf99e9c0
-- title:
--   Joint Eigenvalue Bounds From Any Datum: second hypothesis of lifting
-- statement:
--   The Joint Eigenvalue Bounds From Any Datum construction uses the second hypothesis of lifting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L9-L10

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions

theorem Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.second_hypothesis_of_lifting (D : Formalism.BasicNotions.D7) (C : ℝ) (h : ThinScalesBound.aux₃ D C) : JointEigenvalueBoundsFromAnyDatum.adm2 D := by sorry
