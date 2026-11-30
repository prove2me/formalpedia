-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.pr_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:30:50.92297+00:00
-- url     : https://prove2.me/submissions/6500bb04-4b7e-4adb-8520-116250169e81

import Mathlib
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {Y : Type}
namespace PositivityTheory.KB.ChainCochainPairing
theorem _root_.solution (n : ℕ) (a b : Fin n → Y) : pr n (fun _ => 0) a b = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pr, ih, sub_zero]
end PositivityTheory.KB.ChainCochainPairing
