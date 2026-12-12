-- Prove2me | solution 1 for LogRankBarrierSharp.signApply_pm1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:55:48.678893+00:00
-- url     : https://prove2.me/submissions/3aaa3069-2ba2-4c67-9046-5f05ce0541cf

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E
import Theorems.hex_e4.hex_59.Thm_LogRankBarrierSharp_b3Signs_iff

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution {t : Int × Int × Int} (ht : t ∈ b3Signs) (i : Nat) :
    signApply t i = 1 ∨ signApply t i = -1 := by
  have ⟨h0, h1, h2⟩ := (b3Signs_iff t).mp ht
  unfold signApply
  cases i with
  | zero => exact h0
  | succ i' =>
    cases i' with
    | zero => exact h1
    | succ _ => exact h2
