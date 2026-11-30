-- Prove2me | Theorems.hex_0f.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousAt_of_charts_1e60127beafc
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousAt_of_charts_1e60127beafc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:17:24.619641+00:00
-- url     : https://prove2.me/theorems/0ffed355-c9a9-5c6d-a9f3-b06cd5f879c8
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit continuous At of charts 1e60127beafc: P2 M Ground Theory Heights  Heights Analytic Limit continuous At of charts 1e60127beafc
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit continuous At of charts 1e60127beafc construction uses the P2 M Ground Theory Heights  Heights Analytic Limit continuous At of charts 1e60127beafc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassZero.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassZero.lean#L16-L31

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousAt_of_charts_1e60127beafc {e : ℕ} {X : Type} [TopologicalSpace X] {E : Type}
    [TopologicalSpace E] (A : FinHolAtlas e X) {U : Set X} (hU : IsOpen U) (g : X → E)
    (hg : ∀ j, ContinuousOn (g ∘ (A.chart j).symm) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    {y : X} (hy : y ∈ U) : ContinuousAt g y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«continuousAt_of_charts» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuousAt_of_charts_1e60127beafc
