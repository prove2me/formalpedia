-- Prove2me | solution 1 for GlobalTheory.integral_norm_sub_le_of_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:13:43.611522+00:00
-- url     : https://prove2.me/submissions/936e5e27-ab64-42c5-a561-21dc30cc688d

import Mathlib
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtIntegralDominatedFamily
import Theorems.hex_37.hex_f4.Thm_GlobalTheory_lintegral_enorm_sub_le_of_hasDerivAt_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
open Set Filter Topology
namespace GlobalTheory
theorem _root_.solution {α : Type} [MeasurableSpace α] (μ : Measure α)
    (F F' : ℝ → α → ℂ) (h : ∀ x s, HasDerivAt (fun r => F r x) (F' s x) s)
    (hi : ∀ s, Integrable (F s) μ) (hi' : ∀ s, Integrable (F' s) μ) (a b C : ℝ)
    (hC : ∀ s ∈ uIcc a b, ∫ x, ‖F' s x‖ ∂μ ≤ C) :
    ∫ x, ‖F b x - F a x‖ ∂μ ≤ C * |b - a| := by
  wlog hab : a ≤ b generalizing a b
  · have := this b a (by rwa [uIcc_comm]) (le_of_not_ge hab)
    rw [abs_sub_comm]
    simpa only [norm_sub_rev (F b _)] using this
  have hC0 : 0 ≤ C := le_trans (integral_nonneg fun x => norm_nonneg _) (hC a left_mem_uIcc)
  have := lintegral_enorm_sub_le_of_hasDerivAt_of_le μ F F' h hi hab (ENNReal.ofReal C)
    (fun s hs => by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hi' s)]
      exact ENNReal.ofReal_le_ofReal (hC s (by rwa [uIcc_of_le hab])))
  rw [← ofReal_integral_norm_eq_lintegral_enorm (f := fun x => F b x - F a x) ((hi b).sub (hi a)),
    ← ENNReal.ofReal_mul hC0] at this
  rw [abs_of_nonneg (sub_nonneg.2 hab)]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (sub_nonneg.2 hab))).1 this
end GlobalTheory
