-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.tsum_pos_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:17:12.540393+00:00
-- url     : https://prove2.me/submissions/9f032ee1-3b44-48f4-88a5-61f404651a9d

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Theorems.hex_af.hex_a7.Thm_Formalism_MainNotions_AuxBlock8_Pf_summable_if_of_le
import Theorems.hex_bc.hex_43.Thm_Formalism_MainNotions_AuxBlock8_Pf_summable_odd
import Theorems.hex_70.hex_f5.Thm_Formalism_MainNotions_AuxBlock8_Pf_tsum_odd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (p y : ℝ) (hp : 2 ≤ p) (hy : 0 ≤ y) (w : ℕ → ℝ) (hw : ∀ e, 0 ≤ w e)
    (Q : ℕ → Prop) [DecidablePred Q] (hQ : ∀ e, Q e → Odd e) :
    ∑' e : ℕ, (if Q e then max 0 (y / p ^ e - w e) else 0) ≤ p / (p ^ 2 - 1) * y := by
  classical
  have hpe : ∀ e : ℕ, 0 ≤ y / p ^ e := fun e => div_nonneg hy (by positivity)
  rw [← tsum_odd p y hp (fun e => Odd e) (fun e => Iff.rfl)]
  refine Summable.tsum_le_tsum (fun e => ?_)
    (summable_if_of_le p y hp _ Q (fun e => le_max_left _ _)
      (fun e => max_le (hpe e) (by have := hw e; linarith))) (summable_odd p y hp _)
  by_cases h : Q e
  · rw [if_pos h, if_pos (hQ e h)]
    exact max_le (hpe e) (by have := hw e; linarith)
  · rw [if_neg h]
    split_ifs
    · exact hpe e
    · exact le_rfl
end Formalism.MainNotions.AuxBlock8.Pf
