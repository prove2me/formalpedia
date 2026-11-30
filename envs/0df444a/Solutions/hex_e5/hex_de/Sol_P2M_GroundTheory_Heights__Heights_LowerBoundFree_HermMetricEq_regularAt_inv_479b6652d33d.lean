-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_inv_479b6652d33d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:25.28844+00:00
-- url     : https://prove2.me/submissions/76e171e7-20e8-47e9-8f5a-b3269fd64302

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
theorem _root_.solution {f : Ω} (hf0 : f ≠ 0) (hf : IsUnitAt y f z) :
    IndefiniteRowSideFullHecke.LowerBoundFree.RegularAt y f⁻¹ z := by
  obtain ⟨v, ⟨d, g, h, hg, hh, hy, hyg, hz, hv⟩, hv0⟩ := hf
  have hgz : eval z (map (Int.castRingHom ℂ) g) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hv
    exact hv0 hv
  have hgy : aeval y g ≠ 0 := by
    rw [hyg]
    exact mul_ne_zero hf0 hy
  refine ⟨v⁻¹, d, h, g, hh, hg, hgy, ?_, hgz, ?_⟩
  · rw [hyg, inv_mul_cancel_left₀ hf0]
  · rw [hv, inv_div, div_mul_cancel₀ _ hgz]
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
