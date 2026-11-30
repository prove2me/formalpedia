-- Prove2me | Theorems.hex_15.hex_6a.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_lifting_bounds_of_theorem_c
-- name    : Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.lifting_bounds_of_theorem_c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:10:55.923147+00:00
-- url     : https://prove2.me/theorems/156a9cb2-be5a-51ee-b737-4b7cd5ab86f7
-- title:
--   Joint Eigenvalue Bounds From Any Datum: lifting bounds of theorem c
-- statement:
--   The Joint Eigenvalue Bounds From Any Datum construction uses the lifting bounds of theorem c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L21-L22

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

theorem Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.lifting_bounds_of_theorem_c (D : Formalism.BasicNotions.D7) (C : ℝ) (h : ThinScalesBound.aux₃ D C) : JointEigenvalueBoundsFromAnyDatum.adm10 D := by sorry
