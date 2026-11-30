-- Prove2me | solution 1 for GlobalTheory.NormSumLt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:13:03.668038+00:00
-- url     : https://prove2.me/submissions/ad7f04af-70a6-404d-b48a-235e1026bc72

import Mathlib
import Definitions.hex_b7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormSumLt
import Theorems.hex_1c.hex_de.Thm_GlobalTheory_NormSumLt_norm_sum_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NormSumLt
universe u_1
namespace GlobalTheory.NormSumLt
theorem _root_.solution : ∀ {K : Type u_1} [inst : NormedField K] [IsUltrametricDist K] (s : Finset ℕ) (f : ℕ → K) {r : ℝ}, (0 : ℝ) < r → (∀ i ∈ s, ‖f i‖ < r) → ‖∑ i ∈ s, f i‖ < r :=
  by
  intro K _ _ s f r hr h
  exact norm_sum_lt s f hr h
end GlobalTheory.NormSumLt
