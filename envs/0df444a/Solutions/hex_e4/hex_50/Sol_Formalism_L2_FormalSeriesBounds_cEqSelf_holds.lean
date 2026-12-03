-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.cEqSelf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T04:51:47.750734+00:00
-- url     : https://prove2.me/submissions/30f573ad-056b-4e75-b348-4ec62b50574d

import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
import Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
import Theorems.hex_7a.hex_c2.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_derAt_self
import Theorems.hex_38.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_addM_self
import Theorems.hex_6f.hex_22.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_cEq_of
import Theorems.hex_65.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_sumAt_of
import Theorems.hex_59.hex_63.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_axis0
import Theorems.hex_cb.hex_05.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_exlg
import Theorems.hex_bd.hex_5e.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_u_integral
import Theorems.hex_58.hex_6f.Thm_Formalism_L2_FormalSeriesBounds_FBChart_self_chart_log_constantCoeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open CEqGen
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : CEqSelfSt := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p _ H
  exact cEq_of (Y.rawSelf p) H
    (sumAt_of (Y.rawSelf p) (addM_self Y p) (Y.self_chart_log_constantCoeff p) (Y.rawSelf_axis0 p) (Y.rawSelf_exlg p)
      (Y.rawSelf_u_integral p))
    (derAt_self Y p)
end Formalism.L2.FormalSeriesBounds
