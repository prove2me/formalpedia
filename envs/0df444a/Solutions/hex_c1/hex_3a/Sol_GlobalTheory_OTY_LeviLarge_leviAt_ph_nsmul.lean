-- Prove2me | solution 1 for GlobalTheory.OTY.LeviLarge.leviAt_ph_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:06:30.12703+00:00
-- url     : https://prove2.me/submissions/f41241be-640e-4332-b64c-961861be83b3

import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_26.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtWeightAddNsmulLargeOnCompact
import Theorems.hex_9c.hex_71.Thm_GlobalTheory_OTY_LeviLarge_contDiffAt_ph
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_14.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_Y_leviAt_add
import Theorems.hex_7c.hex_d5.Thm_ReciprocityTheory_L2DbarEstimates_Y_leviAt_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.OTY GlobalTheory.OTY.LeviLarge
namespace GlobalTheory.OTY.LeviLarge
theorem _root_.solution {n : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {ι La : Type} [AddCommGroup La]
    (A : WeightedAtlas n Y ι La) (G H : La) (i : ι) {y : Y} (hy : y ∈ (A.chart i).source)
    (ξ : Fin n → ℂ) : ∀ k : ℕ,
    A.leviAt i (A.ph (G + k • H) i) y ξ = A.leviAt i (A.ph G i) y ξ + k * A.leviAt i (A.ph H i) y ξ
  | 0 => by simp
  | k + 1 => by
    have e : A.ph (G + (k + 1) • H) i =ᶠ[𝓝 y] fun x => A.ph (G + k • H) i x + A.ph H i x := by
      filter_upwards [(A.chart i).open_source.mem_nhds hy] with x hx
      rw [succ_nsmul, ← add_assoc, A.ph_add _ _ i x hx]
    rw [leviAt_congr A i _ _ y hy e ξ,
      leviAt_add A i _ _ y (contDiffAt_ph A _ i hy) (contDiffAt_ph A _ i hy) ξ,
      solution A G H i hy ξ k]
    push_cast; ring
end GlobalTheory.OTY.LeviLarge
