-- Prove2me | solution 1 for PositivityTheory.KB.ChainCochainPairing.cob_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:38:20.188335+00:00
-- url     : https://prove2.me/submissions/c83445c1-3c09-4a28-9848-f157c6f81e2d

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
theorem _root_.solution {m : ℕ} (F : (Fin (m + 2) → Y) → ℝ) (v : Y) (x : Fin (m + 2) → Y) :
    cob F (Fin.cons v x) = F x - cob (fun u => F (Fin.cons v u)) x := by
  unfold cob
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, cons_succAbove_succ]
  have h0 : (fun j : Fin (m + 2) => (Fin.cons v x : Fin (m + 3) → Y) ((0 : Fin (m + 3)).succAbove j)) = x := by
    funext j; simp
  rw [h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
end PositivityTheory.KB.ChainCochainPairing
