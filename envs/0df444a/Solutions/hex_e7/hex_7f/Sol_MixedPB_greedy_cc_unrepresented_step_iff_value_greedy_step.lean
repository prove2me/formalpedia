-- Prove2me | solution 1 for MixedPB.greedy_cc_unrepresented_step_iff_value_greedy_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:15:46.266275+00:00
-- url     : https://prove2.me/submissions/f169c0d8-d12a-49f0-afd8-136b1685f58b

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (hS : ∀ i, I.approvals i ∩ S = ∅) :
    (∀ q, greedyCCScore I S q = projectValue I (fun _ => 1) q) ∧
    ∀ p, (AffordableAt I B S p ∧
        ∀ q, AffordableAt I B S q → greedyCCScore I S q ≤ greedyCCScore I S p) ↔
      (AffordableAt I B S p ∧
        ∀ q, AffordableAt I B S q → projectValue I (fun _ => 1) q ≤ projectValue I (fun _ => 1) p) := by
  have hsc : ∀ q, greedyCCScore I S q = projectValue I (fun _ => 1) q := by
    intro q
    unfold greedyCCScore projectValue
    rw [Finset.filter_true_of_mem (fun i _ => hS i), mul_one]
  refine ⟨hsc, fun p => ?_⟩
  simp only [hsc]
