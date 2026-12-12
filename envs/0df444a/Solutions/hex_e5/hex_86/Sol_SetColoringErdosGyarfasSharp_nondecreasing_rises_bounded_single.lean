-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.nondecreasing_rises_bounded_single
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:36:42.174427+00:00
-- url     : https://prove2.me/submissions/06f537a8-5f57-4492-bda4-5fabf4fd3d89

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem solution (h : Nat → Nat) (M : Nat)
    (hmono : ∀ k, h k ≤ h (k + 1)) (_hbd : ∀ k, h k ≤ M) (K : Nat) :
    sumNat K (fun k => if h k < h (k + 1) then 1 else 0) + h 0 ≤ h K := by
  induction K with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    have hstep := hmono m
    by_cases hlt : h m < h (m + 1)
    · rw [ite_pos hlt]; omega
    · rw [ite_neg hlt]; omega
