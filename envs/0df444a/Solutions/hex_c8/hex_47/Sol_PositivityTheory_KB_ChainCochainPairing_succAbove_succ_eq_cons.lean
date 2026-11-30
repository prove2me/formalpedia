-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.succAbove_succ_eq_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:38:35.872031+00:00
-- url     : https://prove2.me/submissions/092a694e-9a54-46ce-88d6-ade593794b11

import Mathlib
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
import Theorems.hex_7a.hex_16.Thm_PositivityTheory_KB_ChainCochainPairing_cons_succAbove_succ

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
theorem _root_.solution {n : ℕ} (a : Fin (n + 2) → Y) (i : Fin (n + 1)) :
    (fun j : Fin (n + 1) => a ((Fin.succ i).succAbove j)) =
      Fin.cons (a 0) fun j => Fin.tail a (i.succAbove j) := by
  conv_lhs => rw [← Fin.cons_self_tail a]
  exact cons_succAbove_succ _ _ _
end PositivityTheory.KB.ChainCochainPairing
