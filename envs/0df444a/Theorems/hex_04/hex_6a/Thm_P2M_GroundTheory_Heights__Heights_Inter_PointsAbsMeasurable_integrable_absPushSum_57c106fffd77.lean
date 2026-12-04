-- Prove2me | Theorems.hex_04.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointsAbsMeasurable_integrable_absPushSum_57c106fffd77
-- name    : P2M_GroundTheory_Heights__Heights_Inter_PointsAbsMeasurable_integrable_absPushSum_57c106fffd77
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:48:12.947643+00:00
-- url     : https://prove2.me/theorems/046ae8b0-e750-51a6-b91a-8d4afbfda907
-- title:
--   P2 M Ground Theory Heights  Heights Inter Points Abs Measurable integrable abs Push Sum 57c106fffd77: P2 M Ground Theory Heights  Heights Inter Points Abs Measurable integrable abs Push Sum 57c106fffd
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Points Abs Measurable integrable abs Push Sum 57c106fffd77 construction uses the P2 M Ground Theory Heights  Heights Inter Points Abs Measurable integrable abs Push Sum 57c106fffd77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPtsAbsMeasurable.lean#L20-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PPtsAbsMeasurable.lean#L20-L84

import Mathlib
import Definitions.hex_21.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsAbsMeasurable
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d1.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterHironaka
import Definitions.hex_4a.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsAbsMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory Set Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
open GroundTheory.Heights₂.Heights.Inter.PointsAbsMeasurable
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_Inter_PointsAbsMeasurable_integrable_absPushSum_57c106fffd77 [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (q : X → Fin e → ℂ) (S : Set X)
    (hS : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S) = 0)
    (hq : ∀ x ∉ S, ∀ j, x ∈ (A.chart j).source →
      AnalyticAt ℂ (q ∘ (A.chart j).symm) (A.chart j x) ∧
        LinearMap.det (fderiv ℂ (q ∘ (A.chart j).symm) (A.chart j x) :
          (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)) ≠ 0)
    (hfin : ∀ y, (q ⁻¹' {y} \ S).Finite) (g : X → ℝ) (hg : MIntegrable A Φ g) :
    Integrable (fun y => ∑ᶠ x ∈ q ⁻¹' {y} \ S, |g x * pushDens A Φ q x|) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«PointsAbsMeasurable».«integrable_absPushSum» := P2M_GroundTheory_Heights__Heights_Inter_PointsAbsMeasurable_integrable_absPushSum_57c106fffd77
