-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.LineModel.sysFlag_degNum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:15:14.057255+00:00
-- url     : https://prove2.me/submissions/1ea7b8ad-7e8a-4928-a752-20dba69910de

import Mathlib
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Theorems.hex_a9.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_flagTh_zero
import Theorems.hex_56.hex_86.Thm_ReciprocityTheory_AnForm_M_projectiveLine_fubiniStudy_mass_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.LineModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.LineModel
theorem _root_.solution : sysFlag.degNum (fun _ => ((), 0)) = 1 := by
  show mInt p1 (fun _ => flagTh ((), 0)) _ = 1
  rw [flagTh_zero]; exact projectiveLine_fubiniStudy_mass_one
end GlobalTheory.CompanionTheory.Ar.PB.LineModel
