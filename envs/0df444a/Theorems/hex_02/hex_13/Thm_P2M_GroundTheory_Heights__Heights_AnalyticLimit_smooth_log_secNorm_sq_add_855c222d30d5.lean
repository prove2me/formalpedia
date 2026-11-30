-- Prove2me | Theorems.hex_02.hex_13.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_smooth_log_secNorm_sq_add_855c222d30d5
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_smooth_log_secNorm_sq_add_855c222d30d5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:53.389523+00:00
-- url     : https://prove2.me/theorems/0213f372-7750-507a-ba70-6d2ad031f861
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit smooth log sec Norm sq add 855c222d30d5: P2 M Ground Theory Heights  Heights Analytic Limit smooth log sec Norm sq add 855c222d30d5
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit smooth log sec Norm sq add 855c222d30d5 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit smooth log sec Norm sq add 855c222d30d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L40-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepA.lean#L40-L46

import Mathlib
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_e9.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStepA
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
open scoped ContDiff
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsSNC mInt MIntegrable logNormSec)
noncomputable section
variable {e : ℕ} {W : Type} [TopologicalSpace W] {A : FinHolAtlas e W} {L : LocPot W}
  {s : W → W → ℂ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_smooth_log_secNorm_sq_add_855c222d30d5 (hL : IsPotential A L) (hs : IsSection A L s) {ε : ℝ}
    (hε : 0 < ε) : A.Smooth fun x => Real.log (secNorm L s x ^ 2 + ε) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«smooth_log_secNorm_sq_add» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_smooth_log_secNorm_sq_add_855c222d30d5
