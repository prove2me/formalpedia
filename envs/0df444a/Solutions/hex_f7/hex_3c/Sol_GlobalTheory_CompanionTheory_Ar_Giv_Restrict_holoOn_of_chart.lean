-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.holoOn_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:30:30.228322+00:00
-- url     : https://prove2.me/submissions/e27f249c-0888-413c-89e1-61dcb0546c56

import Mathlib
import Definitions.hex_ba.hex_eb.Def_ReciprocityTheory_AnalyticForms_LeviForms_UnifInt
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
import Definitions.hex_1d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformRestrictionStatementHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Restrict
noncomputable section
open ReciprocityTheory.AnForm.M.SimpleNormalCrossingSliceCharts Set
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.Restrict
theorem _root_.solution {e : ℕ} (A : FinHolAtlas e X)
    {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hc : IsCompatChart A ψ) {W : Set X}
    (hW : W ⊆ ψ.source) {G : (Fin e → ℂ) → ℂ} (hG : ∀ y ∈ W, AnalyticAt ℂ G (ψ y)) :
    A.HoloOn W (fun y => G (ψ y)) := by
  intro j z ⟨hz, hzW⟩
  have h1 : AnalyticAt ℂ (ψ ∘ (A.chart j).symm) z := (hc j).1 z ⟨hz, hW hzW⟩
  exact AnalyticAt.comp (g := G) (f := ψ ∘ (A.chart j).symm) (hG _ hzW) h1
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
