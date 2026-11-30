-- Prove2me | solution 1 for Formalism.MainNotions.S.kx_le_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:46:07.804247+00:00
-- url     : https://prove2.me/submissions/6c91aac9-a8ed-4ba9-9f04-92b7f2cb4eb4

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_85.hex_43.Thm_Formalism_MainNotions_S_th_pos
import Theorems.hex_5d.hex_fd.Thm_Formalism_MainNotions_S_scL_XX
import Theorems.hex_ae.hex_04.Thm_Formalism_MainNotions_S_logx_le
import Theorems.hex_83.hex_80.Thm_Formalism_MainNotions_S_logk_le
import Theorems.hex_51.hex_9d.Thm_Formalism_MainNotions_S_scb_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.S
theorem _root_.solution (SzK : SizeK L) (h2 : 2 ≤ XX L) (h3 : 5 / szTh L ≤ XX L) :
    (D.R.k : ℝ) ≤ L.sc.b ∧ L.sc.x ≤ L.sc.b := by
  have hk : (0 : ℝ) < D.R.k := by have := five_le_k (D := D); linarith
  have hx : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  have a := logk_le L SzK
  have b := logx_le L
  have c := pX_div (th_pos L) h2 h3
  have d : XX L ^ 2 ≤ XX L ^ 100 := pX_pow (by linarith) (by norm_num)
  have hl : 0 ≤ Real.log L.sc.x := Real.log_nonneg L.sc.one_lt_alt.le
  rw [scb_eq, scL_XX L]
  constructor
  · rw [← Real.log_le_iff_le_exp hk]; linarith
  · rw [← Real.log_le_iff_le_exp hx]; linarith
end Formalism.MainNotions.S
