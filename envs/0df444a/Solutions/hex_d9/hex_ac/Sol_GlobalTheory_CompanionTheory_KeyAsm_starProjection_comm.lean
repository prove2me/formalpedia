-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KeyAsm.starProjection_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:05:06.537+00:00
-- url     : https://prove2.me/submissions/263fe491-aeb5-441a-b082-22137ca6d4d0

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_06.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KeyPropositionOfComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KeyAsm
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.KeyAsm
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) [S.HasOrthogonalProjection] (U U' : H →L[ℂ] H) (hU : ∀ v, ‖U v‖ = ‖v‖)
    (hUU' : ∀ v, U (U' v) = v) (hS : ∀ v ∈ S, U v ∈ S) (hS' : ∀ v ∈ S, U' v ∈ S) (x : H) :
    S.starProjection (U x) = U (S.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hS _ (Submodule.starProjection_apply_mem S x)) fun w hw => ?_
  let I : H →ₗᵢ[ℂ] H := ⟨U.toLinearMap, hU⟩
  have e : inner ℂ (U x - U (S.starProjection x)) (U (U' w)) =
      inner ℂ (x - S.starProjection x) (U' w) := by
    rw [← map_sub]
    exact I.inner_map_map _ _
  rw [hUU'] at e
  rw [e]
  exact Submodule.starProjection_inner_eq_zero _ _ (hS' w hw)
end GlobalTheory.CompanionTheory.KeyAsm
