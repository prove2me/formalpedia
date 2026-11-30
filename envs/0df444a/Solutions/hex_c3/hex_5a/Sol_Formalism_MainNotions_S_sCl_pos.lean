-- Prove2me | solution 1 for Formalism.MainNotions.S.sCl_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:18:38.648977+00:00
-- url     : https://prove2.me/submissions/0f6c04f6-d935-4946-81e9-93c1a796ce42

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
import Theorems.hex_7b.hex_ec.Thm_Formalism_MainNotions_FamCore_exists_pt
import Theorems.hex_39.hex_81.Thm_Formalism_MainNotions_FamP_params_CCount
import Theorems.hex_f6.hex_89.Thm_Formalism_MainNotions_FamP_params_CDel
import Theorems.hex_78.hex_7e.Thm_Formalism_MainNotions_FamP_params_CfL
import Theorems.hex_ad.hex_81.Thm_Formalism_MainNotions_FamP_params_Cgap
import Theorems.hex_47.hex_01.Thm_Formalism_MainNotions_FamP_params_Cw
import Theorems.hex_61.hex_ef.Thm_Formalism_MainNotions_FamP_params_height_rank_constant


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
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions.S
theorem _root_.solution : 0 < sCl Fm := by
  obtain ⟨x, -, hx, -, ⟨i⟩⟩ := Fm.toFamCore.exists_pt 0
  unfold sCl
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))))
  · rw [← Fm.params_CfL _ hx i]; exact (Fm.params _ hx i).CfL_pos
  · rw [← Fm.params_Cw _ hx i]; exact (Fm.params _ hx i).Cw_pos
  · rw [← Fm.params_CDel _ hx i]; exact (Fm.params _ hx i).CDel_pos
  · rw [← Fm.params_CCount _ hx i]; exact (Fm.params _ hx i).CCount_pos
  · rw [← Fm.params_height_rank_constant _ hx i]; exact (Fm.params _ hx i).Ch0r_pos
  · rw [← Fm.params_Cgap _ hx i]; exact (Fm.params _ hx i).Cgap_pos
end Formalism.MainNotions.S
