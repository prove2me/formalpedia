-- Prove2me | solution 1 for LogRankBarrierSharp.sumInt_rev
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:58:52.193081+00:00
-- url     : https://prove2.me/submissions/75f544df-70e3-4a71-9b04-f87788b9cff8

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E
import Theorems.hex_e4.hex_6a.Thm_LogRankBarrierSharp_sumInt_congr
import Theorems.hex_d4.hex_a0.Thm_LogRankBarrierSharp_sumInt_shift_head

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution (f : Nat → Int) : ∀ n : Nat,
    sumInt n (fun i => f (n - 1 - i)) = sumInt n f := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumInt_shift_head (fun i => f (m + 1 - 1 - i)) m]
    have h0 : m + 1 - 1 - 0 = m := by omega
    rw [h0]
    have htail : sumInt m (fun i => f (m + 1 - 1 - (i + 1))) = sumInt m (fun i => f (m - 1 - i)) := by
      apply sumInt_congr
      intro i hi
      congr 1; omega
    rw [htail, ih]
    simp only [sumInt]
    omega
