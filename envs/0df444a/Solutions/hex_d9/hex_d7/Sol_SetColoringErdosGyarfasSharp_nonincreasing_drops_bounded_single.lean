-- Prove2me | solution 1 for SetColoringErdosGyarfasSharp.nonincreasing_drops_bounded_single
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:36:53.616135+00:00
-- url     : https://prove2.me/submissions/d30a401e-becc-4e28-823f-1b0f334e2380

import Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR

open SetColoringErdosGyarfasSharp

theorem solution (h : Nat → Nat)
    (hmono : ∀ k, h (k + 1) ≤ h k) (K : Nat) :
    sumNat K (fun k => if h (k + 1) < h k then 1 else 0) + h K ≤ h 0 := by
  induction K with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    have hstep := hmono m
    by_cases hlt : h (m + 1) < h m
    · rw [ite_pos hlt]; omega
    · rw [ite_neg hlt]; omega
