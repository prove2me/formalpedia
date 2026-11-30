-- Prove2me | solution 1 for GlobalTheory.T.lSeries_twist_natPow_eq_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:41:42.795526+00:00
-- url     : https://prove2.me/submissions/2ca4c5af-f874-47ba-ac1c-145444069364

import Mathlib
import Definitions.hex_ab.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesShiftTwist
import Mathlib
import Definitions.hex_f6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesShiftTwistStatement
import Theorems.hex_a3.hex_7d.Thm_GlobalTheory_lseries_shift_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (ψ g : ℕ → ℂ) (s : ℝ), 1 ≤ e → LSeries (fun n : ℕ => ψ n * (n : ℂ) ^ (e - 1) * g n) (((2 * (e : ℝ) + s : ℝ)) : ℂ) = LSeries (fun n => ψ n * g n) ((e + 1 : ℝ) + s : ℝ) := by
  first | exact @GlobalTheory.lseries_shift_twist | exact GlobalTheory.lseries_shift_twist | (intros; apply GlobalTheory.lseries_shift_twist <;> assumption)
end _root_.GlobalTheory.T
