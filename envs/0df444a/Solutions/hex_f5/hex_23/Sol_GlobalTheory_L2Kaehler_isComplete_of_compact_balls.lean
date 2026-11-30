-- Prove2me | solution 1 for GlobalTheory.L2Kaehler.isComplete_of_compact_balls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:12:20.927192+00:00
-- url     : https://prove2.me/submissions/8abd6ff5-ce3b-47cd-9ed6-26e9f088ade7

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.L2Kaehler
open MeasureTheory Filter Topology ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open scoped ContDiff ENNReal Matrix ComplexOrder
noncomputable section
variable {n : ℕ}
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]
namespace GlobalTheory.L2Kaehler
theorem _root_.solution (A : WeightedAtlas n Y ι La)
    (H : ι → Y → Matrix (Fin n) (Fin n) ℂ) {r : ℝ≥0∞} (hr : 0 < r)
    (h : ∀ x, ∃ K, IsCompact K ∧ ∀ y, lengthDist A H x y < r → y ∈ K) : IsComplete A H := by
  intro u hu
  obtain ⟨N, hN⟩ := hu r hr
  obtain ⟨K, hK, hb⟩ := h (u N)
  obtain ⟨x, -, hx⟩ := hK.exists_mapClusterPt (f := atTop) (u := u)
    (le_principal_iff.2 (mem_map.2 (eventually_atTop.2 ⟨N, fun k hk => hb _ (hN N le_rfl k hk)⟩)))
  exact ⟨x, hx⟩
end GlobalTheory.L2Kaehler
