-- Prove2me | solution 1 for GlobalTheory.UnipAvg.tsum_setLIntegral_eq_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:29:34.047553+00:00
-- url     : https://prove2.me/submissions/cc4a123c-2b89-429a-badf-75756307f8db

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
import Theorems.hex_af.hex_95.Thm_GlobalTheory_UnipAvg_tsum_eq_tsum_quotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open GlobalTheory GlobalTheory.UnipAvg
variable {U : Type*} [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableInv U]
omit [MeasurableInv U]
namespace GlobalTheory.UnipAvg
theorem _root_.solution (ν : Measure U) [ν.IsMulLeftInvariant]
    (U₀ L : Subgroup U) [Countable U₀] (hle : U₀ ≤ L) {D : Set U} (hD : IsFundamentalDomain U₀ D ν)
    (ψ : U → ℝ≥0∞) :
    ∑' l : L, ∫⁻ u in D, ψ (l * u) ∂ν = ∑' _q : L ⧸ U₀.subgroupOf L, ∫⁻ u, ψ u ∂ν := by
  haveI : SMulInvariantMeasure U₀ U ν := ⟨fun γ s _ => measure_preimage_mul ν (γ : U) s⟩
  rw [tsum_eq_tsum_quotient (U₀.subgroupOf L)]
  refine tsum_congr fun q => ?_
  rw [← lintegral_mul_left_eq_self ψ ((q.out : L) : U), hD.lintegral_eq_tsum'',
    ← (Subgroup.subgroupOfEquivOfLe hle).toEquiv.tsum_eq]
  refine tsum_congr fun b => lintegral_congr fun u => ?_
  congr 1
  exact mul_assoc _ _ _
end GlobalTheory.UnipAvg
