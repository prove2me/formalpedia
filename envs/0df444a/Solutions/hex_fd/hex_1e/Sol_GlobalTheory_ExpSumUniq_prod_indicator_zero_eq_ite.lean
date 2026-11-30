-- Prove2me | solution 1 for GlobalTheory.ExpSumUniq.prod_indicator_zero_eq_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:42:24.637274+00:00
-- url     : https://prove2.me/submissions/b1b71f20-0837-4d35-a405-60fdce823954

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq
namespace GlobalTheory.ExpSumUniq
theorem _root_.solution {N : ℕ} (μ : Fin N → ℝ) : ∏ j, lim0 (μ j) = if μ = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [lim0]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [lim0] using hj)
end GlobalTheory.ExpSumUniq
