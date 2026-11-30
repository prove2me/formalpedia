-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.logNormSec_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:06:29.450878+00:00
-- url     : https://prove2.me/submissions/90fe4d7d-ffce-420c-aa7d-eecfeeae8bf6

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Theorems.hex_51.hex_33.Thm_ReciprocityTheory_AnForm_P_fubiniStudy_first_term_nonneg
import Theorems.hex_98.hex_b0.Thm_ReciprocityTheory_AnForm_P_logNormSec_coe
import Theorems.hex_44.hex_08.Thm_ReciprocityTheory_AnForm_P_logNormSec_infty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (y : OnePoint ℂ) : logNormSec fsPot projectiveLinePairSection y ≤ 0 := by
  induction y using OnePoint.rec with
  | infty => rw [logNormSec_infty]
  | coe z =>
    rw [logNormSec_coe]
    have h := fubiniStudy_first_term_nonneg (by positivity : (0 : ℝ) ≤ ‖z‖ ^ 2)
    linarith
end ReciprocityTheory.AnForm.P
