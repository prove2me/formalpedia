-- Prove2me | solution 1 for BootstrapPercolationCore.r_closed_barrier_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:41:57.179361+00:00
-- url     : https://prove2.me/submissions/c7a6f8e6-a116-434e-9df2-910da108c619

import Definitions.hex_9a.hex_5b.Def_BootstrapPercolationCore_9GTR9V
import Theorems.hex_9b.hex_e3.Thm_BootstrapPercolationCore_bp_extensive_and_monotone

open BootstrapPercolationCore

theorem solution {n : Nat} (Adj : Fin n → Fin n → Bool) (r : Nat)
    (S : Fin n → Bool) (hclosed : IsRClosed Adj r S) :
    (∀ t : Nat, bpIter Adj r t S = S) ∧
    (∀ (t : Nat) (A : Fin n → Bool), SubSet A S → SubSet (bpIter Adj r t A) S) := by
  have hfix1 : bpStep Adj r S = S := by
    funext v
    unfold bpStep
    cases hSv : S v
    · simp only [Bool.false_or]
      have hlt := hclosed v hSv
      exact decide_eq_false (by omega)
    · rfl
  have hfix : ∀ t : Nat, bpIter Adj r t S = S := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => unfold bpIter; rw [ih, hfix1]
  refine ⟨hfix, ?_⟩
  intro t A hAS
  have hmono := (bp_extensive_and_monotone Adj r).2.2 t A S hAS
  rw [hfix t] at hmono
  exact hmono
