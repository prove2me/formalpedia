-- Prove2me | solution 1 for EuclideanMeanWidthCore.ge_minFin_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:58:34.799564+00:00
-- url     : https://prove2.me/submissions/61a6e214-b8cb-4c7f-a72b-1c267b628a13

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem solution (n : Nat) (f : Fin (n + 1) → Int) (B : Int) (h : ∀ i, B ≤ f i) :
    B ≤ minFin n f := by
  induction n with
  | zero => exact h ⟨0, Nat.zero_lt_one⟩
  | succ m ih =>
    simp only [minFin]
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _)
    have h2 := h ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    omega
