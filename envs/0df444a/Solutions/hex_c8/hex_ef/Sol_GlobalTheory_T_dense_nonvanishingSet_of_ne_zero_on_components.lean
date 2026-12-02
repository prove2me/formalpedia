-- Prove2me | solution 1 for GlobalTheory.T.dense_nonvanishingSet_of_ne_zero_on_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:03.716206+00:00
-- url     : https://prove2.me/submissions/5a43c19c-02f2-4de8-a7c8-81eadada674a

import Mathlib
import Definitions.hex_58.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseNonvanishingSetOfNeZeroOnComponents
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_7d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseNonvanishingSetOfNeZeroOnComponentsStatement
import Theorems.hex_25.hex_b2.Thm_GlobalTheory_nz_dense_of_ne_zero_on_components


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (Λ : La) (τ : ι → Y → ℂ) (T : Set Y), A.IsSec Λ τ → (∀ y, ∃ P ∈ T, P ∈ connectedComponent y) → (∀ P ∈ T, τ (A.pick P) P ≠ 0) → Dense (nz A τ) := by
  first | exact @GlobalTheory.nz_dense_of_ne_zero_on_components | exact GlobalTheory.nz_dense_of_ne_zero_on_components | (intros; apply GlobalTheory.nz_dense_of_ne_zero_on_components <;> assumption)
end _root_.GlobalTheory.T
