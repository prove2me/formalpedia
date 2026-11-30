-- Prove2me | Theorems.hex_01.hex_39.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_expand_5a6e04f343a5
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_expand_5a6e04f343a5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:11:13.445198+00:00
-- url     : https://prove2.me/theorems/0139d471-0d43-4a5d-9b92-bbe0f1a9fb81
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit m Int expand 5a6e04f343a5: P2 M Ground Theory Heights  Heights Analytic Limit m Int expand 5a6e04f343a5
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit m Int expand 5a6e04f343a5 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit m Int expand 5a6e04f343a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPolynomialInWeights.lean#L51-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPolynomialInWeights.lean#L51-L95

import Mathlib
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_31.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPolynomialInWeights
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
open MeasureTheory
open ReciprocityTheory.AnForm (hessC maDens mdisc)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens integralWith
  MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_expand_5a6e04f343a5 [CompactSpace X] [T2Space X] (A : FinHolAtlas D X) (Φ : Fin D → LocPot X)
    (B : Fin D → ι → LocPot X) (hB : ∀ k o, IsPotential A (B k o)) (x : ι → ℝ)
    (hΦ : ∀ k b z, (Φ k).φ b z = ∑ o, x o * (B k o).φ b z) (g : X → ℝ) (w : ι → X → ℝ)
    (hw : ∀ o j, ContinuousOn (fun y => w o ((A.chart j).symm y)) (A.chart j).target)
    (hg : ∀ p, g p = ∑ o, x o * w o p) :
    mInt A Φ g =
      ∑ o, ∑ σ : Fin D → ι, (x o * ∏ k, x (σ k)) * mInt A (fun k => B k (σ k)) (w o) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«mInt_expand» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_expand_5a6e04f343a5
