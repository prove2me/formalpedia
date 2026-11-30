-- Prove2me | Theorems.hex_07.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_potForm_contDiffAt_0cea821284b5
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_potForm_contDiffAt_0cea821284b5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:11:50.760723+00:00
-- url     : https://prove2.me/theorems/07b9b1b1-a0fd-5352-90f0-f5a18d063b9a
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass pot Form cont Diff At 0cea821284b5: P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass pot Form cont Diff At 0cea82
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass pot Form cont Diff At 0cea821284b5 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Tail Log Of Mass pot Form cont Diff At 0cea821284b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PTailLogOfMassCharts.lean#L18-L28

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_potForm_contDiffAt_0cea821284b5 (hYo : IsOpen Yo) (hth : IsPotential A th)
    (hu : ∀ i, A.SmoothOn Yo (u i)) (i : Fin D) (x : X) (k : Fin A.n) {y : Fin D → ℂ}
    (hy : y ∈ (A.chart k).target) (hyYo : (A.chart k).symm y ∈ Yo)
    (hyU : (A.chart k).symm y ∈ th.U x) :
    ContDiffAt ℝ 2 ((potForm th (u i)).φ x ∘ (A.chart k).symm) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«TailLogOfMass».«potForm_contDiffAt» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_potForm_contDiffAt_0cea821284b5
