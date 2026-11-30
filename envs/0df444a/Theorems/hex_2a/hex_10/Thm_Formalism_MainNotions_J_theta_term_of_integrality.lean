-- Prove2me | Theorems.hex_2a.hex_10.Thm_Formalism_MainNotions_J_theta_term_of_integrality
-- name    : Formalism.MainNotions.J.theta_term_of_integrality
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:10:24.2908+00:00
-- url     : https://prove2.me/theorems/2a103223-d892-529a-b5bb-169992d555ec
-- title:
--   J: theta term of integrality
-- statement:
--   The J construction uses the theta term of integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLs.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/DIVfromGLs.lean#L71-L74

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_1f.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLs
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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.theta_term_of_integrality (D : D7) (large₂ : SizeData₂ D) (Cn C cL : ℝ) (T : Formalism.MainNotions.TaylorLogMetric.Tor D) (e : Formalism.MainNotions.TaylorLogMetric.FamE D)
    (hth : Formalism.MainNotions.TaylorLogMetric.th22 D T C e) (hfree : Formalism.MainNotions.GlobalTheoryTheory.ThFree D) (hl : Formalism.MainNotions.GlobalTheoryTheory.ThLinkLe D T e)
    (hN : NumsL D large₂ Cn cL) : Formalism.MainNotions.placeRankTwoOne.GenusOneThetaNorm D large₂ (C * (1 + Cn) * cL) := by sorry
