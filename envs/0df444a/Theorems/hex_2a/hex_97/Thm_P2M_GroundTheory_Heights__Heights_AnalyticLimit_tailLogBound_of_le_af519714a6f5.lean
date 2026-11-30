-- Prove2me | Theorems.hex_2a.hex_97.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_of_le_af519714a6f5
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_of_le_af519714a6f5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:48:41.078791+00:00
-- url     : https://prove2.me/theorems/2a97e6cc-76dd-52ff-9866-f9d6f44f2a5a
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound of le af519714a6f5: P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound of le af519714a6f5
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound of le af519714a6f5 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit tail Log Bound of le af519714a6f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListTailLogSmooth.lean#L81-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PListTailLogSmooth.lean#L81-L151

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_b8.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLogSmooth
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open ReciprocityTheory.AnForm.A (coordDiv)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_of_le_af519714a6f5 [CompactSpace X] [T2Space X] {Yo : Set X} (hYo : IsOpen Yo)
    {r r' : X → ℝ} (hr : ContinuousOn r Yo) (hle : ∀ x ∈ Yo, r x ≤ r' x) {T : Fin D → LocPot X}
    (hpot : ∀ i, IsPotential A (T i)) (hnn : ∀ i, FormNonneg A Yo (T i)) {CE : ℝ}
    (h : TailLogBound A Yo r' T CE) : TailLogBound A Yo r T CE := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«tailLogBound_of_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_of_le_af519714a6f5
