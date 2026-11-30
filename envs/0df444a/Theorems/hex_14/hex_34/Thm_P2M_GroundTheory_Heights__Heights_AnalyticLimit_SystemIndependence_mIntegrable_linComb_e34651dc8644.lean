-- Prove2me | Theorems.hex_14.hex_34.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_linComb_e34651dc8644
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_linComb_e34651dc8644
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:14:21.980048+00:00
-- url     : https://prove2.me/theorems/14349fd5-728d-4548-b065-0ee03af98117
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Integrable lin Comb e34651dc8644: P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Integrable lin Comb
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Integrable lin Comb e34651dc8644 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Integrable lin Comb e34651dc8644 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/SystemIndependence.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/SystemIndependence.lean#L23-L27

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_ae.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StProductBounds
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.SystemIndependence
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_linComb_e34651dc8644 (A : FinHolAtlas D X) (Φ : Fin D → LocPot X) (c : ℝ) {f f' : X → ℝ}
    (hf : MIntegrable A Φ f) (hf' : MIntegrable A Φ f') :
    MIntegrable A Φ (fun x => c * f x + f' x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«SystemIndependence».«mIntegrable_linComb» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_linComb_e34651dc8644
