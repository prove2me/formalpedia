-- Prove2me | Theorems.hex_3b.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_tendsto_logPow_div_23d2f39c4ab3
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_tendsto_logPow_div_23d2f39c4ab3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:10:37.713307+00:00
-- url     : https://prove2.me/theorems/3bbbfa61-2903-5d51-a37d-fb053b5312ae
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error tendsto log Pow div 23d2f39c4ab3: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error tendsto log Pow div 23d2f39c4a
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error tendsto log Pow div 23d2f39c4ab3 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error tendsto log Pow div 23d2f39c4ab3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L96-L99

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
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
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_tendsto_logPow_div_23d2f39c4ab3 (n : ℕ) :
    Tendsto (fun t => Real.log (ell t) ^ n / ell t) (𝓝[>] 0) (𝓝 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassError».«tendsto_logPow_div» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_tendsto_logPow_div_23d2f39c4ab3
