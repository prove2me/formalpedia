-- Prove2me | solution 1 for LogRankBarrierSharp.sumInt_shift_head
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:58:35.438055+00:00
-- url     : https://prove2.me/submissions/34d98db2-9b35-434d-a477-536fbb128f94

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (f : Nat → Int) : ∀ n : Nat,
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by
  intro n
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    simp only [sumInt] at ih ⊢
    rw [ih]
    omega
