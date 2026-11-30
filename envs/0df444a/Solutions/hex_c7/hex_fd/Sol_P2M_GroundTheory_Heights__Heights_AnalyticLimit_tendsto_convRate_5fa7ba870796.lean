-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendsto_convRate_5fa7ba870796
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:38:10.856675+00:00
-- url     : https://prove2.me/submissions/721df6fb-c526-416f-8cfb-1db473e45e76

import Mathlib
import Definitions.hex_f1.hex_f5.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Measure
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Theorems.hex_f2.hex_58.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendsto_ell_4f8a46707dae
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_5f.hex_1f.Thm_ReciprocityTheory_AnForm_M_integral_chartPartMeasure
import Theorems.hex_ce.hex_42.Thm_ReciprocityTheory_AnForm_M_isFiniteMeasure_chartPartMeasure
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable ChartPartition integralWith
  locDens chartPartMeasure integral_chartPartMeasure isFiniteMeasure_chartPartMeasure existsPartition
  locDensCont mIntegrableCont)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution (D : ℕ) (C : ℝ) : Tendsto (convRate D C) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_ell
  have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (D + 1) one_ne_zero).comp tendsto_ell
  have h := (h1.add h2).const_mul C
  show Tendsto (fun t => C * (Real.log (ell t) / ell t + Real.log (ell t) ^ (D + 1) / ell t)) _ _
  simpa [Function.comp_def] using h
end GroundTheory.Heights₂.Heights.AnalyticLimit
