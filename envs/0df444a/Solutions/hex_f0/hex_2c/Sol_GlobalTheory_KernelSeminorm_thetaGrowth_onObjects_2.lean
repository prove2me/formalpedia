-- Prove2me | solution 2 for GlobalTheory.KernelSeminorm.thetaGrowth_onObjects
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:03:52.192544+00:00
-- url     : https://prove2.me/submissions/4b2739fa-ee97-406b-8448-4e286c590df5

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Definitions.hex_c7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelModerateGrowthWithSeminorms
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
open GlobalTheory GlobalTheory.KernelSeminorm
theorem _root_.solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.ThetaKernelGrowth.ThetaGrowth D := by
  first
  | exact (fun D => (GlobalTheory.KernelSeminorm.thetaGrowth D))
  | (intros; exact (fun D => (GlobalTheory.KernelSeminorm.thetaGrowth D)))
  | (apply GlobalTheory.KernelSeminorm.thetaGrowth <;> first | assumption | infer_instance)
