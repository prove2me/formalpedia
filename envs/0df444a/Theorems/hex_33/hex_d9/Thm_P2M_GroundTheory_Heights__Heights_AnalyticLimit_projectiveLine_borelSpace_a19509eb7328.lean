-- Prove2me | Theorems.hex_33.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_projectiveLine_borelSpace_a19509eb7328
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_projectiveLine_borelSpace_a19509eb7328
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:56.946408+00:00
-- url     : https://prove2.me/theorems/33d9604e-dd5b-5c93-9c58-da83db248618
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit projective Line borel Space a19509eb7328: P2 M Ground Theory Heights  Heights Analytic Limit projective Line borel Space a19509eb7328
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit projective Line borel Space a19509eb7328 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit projective Line borel Space a19509eb7328 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceRate.lean#L209-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceRate.lean#L209-L209

import Mathlib
import Definitions.hex_f1.hex_f5.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Measure
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_5f.hex_1f.Thm_ReciprocityTheory_AnForm_M_integral_chartPartMeasure
import Theorems.hex_ce.hex_42.Thm_ReciprocityTheory_AnForm_M_isFiniteMeasure_chartPartMeasure
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_67.hex_ae.Thm_ReciprocityTheory_AnForm_M_projLine_isSmoothPotential

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable ChartPartition integralWith
  locDens chartPartMeasure integral_chartPartMeasure isFiniteMeasure_chartPartMeasure existsPartition
  locDensCont mIntegrableCont)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open ReciprocityTheory.AnForm.M (p1 fsPot projLine_isSmoothPotential)
attribute [local instance] projectiveLineBorel

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_projectiveLine_borelSpace_a19509eb7328 : BorelSpace (OnePoint ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«projectiveLine_borelSpace» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_projectiveLine_borelSpace_a19509eb7328
