-- Prove2me | Theorems.hex_41.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_weight_nonneg_5d8d43ad90ff
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_weight_nonneg_5d8d43ad90ff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:14:09.222979+00:00
-- url     : https://prove2.me/theorems/415e7348-9380-5f25-9dda-eede700152f4
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass weight nonneg 5d8d43ad90ff: P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass weight nonneg 5d8d43ad90ff
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass weight nonneg 5d8d43ad90ff construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass weight nonneg 5d8d43ad90ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L79-L86

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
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
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X}
  {th : LocPot X} {u : Fin D → X → ℝ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_weight_nonneg_5d8d43ad90ff (hYo : IsOpen Yo) (hth : IsPotential A th)
    (hu : ∀ i, A.SmoothOn Yo (u i)) (hnn : ∀ i, FormNonneg A Yo (potForm th (u i)))
    (P : ChartPartition A) (h : X → ℝ) (h0 : ∀ x, 0 ≤ h x) (hoff : ∀ x, x ∉ Yo → h x = 0)
    (i : Fin A.n) {z : Fin D → ℂ} (hz : z ∈ (A.chart i).target) :
    0 ≤ P.χ i ((A.chart i).symm z) * h ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailLogOfMass».«weight_nonneg» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_weight_nonneg_5d8d43ad90ff
