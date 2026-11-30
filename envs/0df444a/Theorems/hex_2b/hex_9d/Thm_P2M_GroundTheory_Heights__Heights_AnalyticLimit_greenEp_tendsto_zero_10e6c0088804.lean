-- Prove2me | Theorems.hex_2b.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_tendsto_zero_10e6c0088804
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_tendsto_zero_10e6c0088804
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:16:55.502632+00:00
-- url     : https://prove2.me/theorems/2b9d46ac-2be5-5575-8e3e-fa50ee5e7b64
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit green Ep tendsto zero 10e6c0088804: P2 M Ground Theory Heights  Heights Analytic Limit green Ep tendsto zero 10e6c0088804
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit green Ep tendsto zero 10e6c0088804 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit green Ep tendsto zero 10e6c0088804 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassZero.lean#L86-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassZero.lean#L86-L95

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_tendsto_zero_10e6c0088804 {W : Type} [TopologicalSpace W] (L : LocPot W) (s : W → W → ℂ)
    (x : W) : Tendsto (fun ε => greenEp L s ε x) (𝓝[>] 0) (𝓝 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«greenEp_tendsto_zero» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_greenEp_tendsto_zero_10e6c0088804
