-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Restrict.coord_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:25:24.685489+00:00
-- url     : https://prove2.me/submissions/340811ec-525e-418c-80c7-46ea7541d432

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
theorem _root_.solution {e r : ℕ} {ψ : OpenPartialHomeomorph X (Fin e → ℂ)}
    {σ : Fin r → Option (Fin e)} {W : Fin r → Set X}
    (hW : ∀ k, W k ∩ ψ.source = {y ∈ ψ.source | ∃ i, σ k = some i ∧ ψ y i = 0}) (k : Fin r)
    {x : X} (hx : x ∈ W k) (hxs : x ∈ ψ.source) :
    ∃ i, σ k = some i ∧ ∀ y ∈ ψ.source, y ∈ W k ↔ ψ y i = 0 := by
  have hp : x ∈ W k ∩ ψ.source := ⟨hx, hxs⟩
  rw [hW k] at hp
  obtain ⟨-, i, hi, -⟩ := hp
  refine ⟨i, hi, fun y hy => ⟨fun hyW => ?_, fun h0 => ?_⟩⟩
  · have : y ∈ W k ∩ ψ.source := ⟨hyW, hy⟩
    rw [hW k] at this
    obtain ⟨-, i', hi', h0⟩ := this
    obtain rfl : i = i' := Option.some_injective _ (hi.symm.trans hi')
    exact h0
  · have : y ∈ {y ∈ ψ.source | ∃ i, σ k = some i ∧ ψ y i = 0} := ⟨hy, i, hi, h0⟩
    rw [← hW k] at this
    exact this.1
end GlobalTheory.CompanionTheory.Ar.Giv.Restrict
