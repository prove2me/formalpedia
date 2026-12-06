-- Prove2me | solution 3 for GlobalTheory.T.thetaKernel_moderateGrowth_with_seminorms
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:02:47.531503+00:00
-- url     : https://prove2.me/submissions/16eb504c-3d2b-42ef-9988-888f48aadc5f

import Mathlib
import Definitions.hex_c7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelModerateGrowthWithSeminorms
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_49.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelModerateGrowthWithSeminormsStatement
import Theorems.hex_ac.hex_5a.Thm_GlobalTheory_KernelSeminorm_thetaGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.ThetaKernelGrowth.ThetaGrowth D := by
  first
  | exact (fun D => (GlobalTheory.KernelSeminorm.thetaGrowth D))
  | (intros; exact (fun D => (GlobalTheory.KernelSeminorm.thetaGrowth D)))
  | (apply GlobalTheory.KernelSeminorm.thetaGrowth <;> first | assumption | infer_instance)
