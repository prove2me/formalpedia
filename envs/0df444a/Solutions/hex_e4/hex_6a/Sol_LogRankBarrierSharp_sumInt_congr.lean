-- Prove2me | solution 1 for LogRankBarrierSharp.sumInt_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:58:18.880223+00:00
-- url     : https://prove2.me/submissions/a0ad0823-3b35-4179-8f84-bb01d6f2de51

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (f g : Nat → Int) : ∀ n : Nat,
    (∀ i, i < n → f i = g i) → sumInt n f = sumInt n g := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    simp only [sumInt]
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]
