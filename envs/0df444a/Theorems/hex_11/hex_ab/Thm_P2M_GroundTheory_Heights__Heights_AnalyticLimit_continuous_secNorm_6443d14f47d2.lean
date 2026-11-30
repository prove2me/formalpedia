-- Prove2me | Theorems.hex_11.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_secNorm_6443d14f47d2
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_secNorm_6443d14f47d2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:17:27.067865+00:00
-- url     : https://prove2.me/theorems/11abd5e2-970d-5b45-9959-6c112c4c3cb5
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit continuous sec Norm 6443d14f47d2: P2 M Ground Theory Heights  Heights Analytic Limit continuous sec Norm 6443d14f47d2
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit continuous sec Norm 6443d14f47d2 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit continuous sec Norm 6443d14f47d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassZero.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassZero.lean#L33-L46

import Mathlib
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_25.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassZero
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Theorems.hex_c4.hex_9e.Thm_ReciprocityTheory_AnForm_M_logNormIntegrable
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm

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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh IsPosPot IsSection logNormSec mInt
  MIntegrable maMeasure maMeasure_thm logNormIntegrable mIntegrableCont)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_secNorm_6443d14f47d2 {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (L : LocPot X) (s : X → X → ℂ) (hL : IsPotential A L) (hs : IsSection A L s) :
    Continuous (secNorm L s) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«continuous_secNorm» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_secNorm_6443d14f47d2
