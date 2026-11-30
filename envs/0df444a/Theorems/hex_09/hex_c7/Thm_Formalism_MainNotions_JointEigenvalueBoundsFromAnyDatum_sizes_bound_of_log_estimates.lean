-- Prove2me | Theorems.hex_09.hex_c7.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_sizes_bound_of_log_estimates
-- name    : Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.sizes_bound_of_log_estimates
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:10:57.173721+00:00
-- url     : https://prove2.me/theorems/09c7aabc-e581-52c3-97d5-e1abf231ba73
-- title:
--   Joint Eigenvalue Bounds From Any Datum: sizes bound of log estimates
-- statement:
--   The Joint Eigenvalue Bounds From Any Datum construction uses the sizes bound of log estimates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/JointEvBounds.lean#L18-L19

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

theorem Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.sizes_bound_of_log_estimates (D : Formalism.BasicNotions.D7) (C : ℝ) (h : ThinScalesBound.aux₃ D C) : JointEigenvalueBoundsFromAnyDatum.adm5 D := by sorry
