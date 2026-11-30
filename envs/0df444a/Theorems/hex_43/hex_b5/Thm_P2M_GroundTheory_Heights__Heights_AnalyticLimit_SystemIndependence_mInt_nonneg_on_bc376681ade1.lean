-- Prove2me | Theorems.hex_43.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mInt_nonneg_on_bc376681ade1
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mInt_nonneg_on_bc376681ade1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:36:38.201676+00:00
-- url     : https://prove2.me/theorems/43b5bf85-a4de-5239-9a5e-6f66cd8636e3
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Int nonneg on bc376681ade1: P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Int nonneg on bc376681ade1
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Int nonneg on bc376681ade1 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Int nonneg on bc376681ade1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/SystemIndependence.lean#L42-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/SystemIndependence.lean#L42-L59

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mInt_nonneg_on_bc376681ade1 (A : FinHolAtlas D X) (V : Set X) (Φ : Fin D → LocPot X)
    (hpot : ∀ i, IsPotential A (Φ i)) (hnn : ∀ i, FormNonneg A V (Φ i)) (f : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hf0 : ∀ x ∉ V, f x = 0) : 0 ≤ mInt A Φ f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«SystemIndependence».«mInt_nonneg_on» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mInt_nonneg_on_bc376681ade1
