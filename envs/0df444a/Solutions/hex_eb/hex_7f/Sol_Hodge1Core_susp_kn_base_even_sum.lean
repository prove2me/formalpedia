-- Prove2me | solution 1 for Hodge1Core.susp_kn_base_even_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:21:28.816996+00:00
-- url     : https://prove2.me/submissions/dc59c60f-d9c4-4a29-93ad-7ded36ab3b19

import Definitions.hex_00.hex_62.Def_Hodge1LaplacianSNFCore_95RVFB

open Hodge1Core

theorem solution (k : Nat) (hk : 2 ≤ k) :
    let n := 2 * k
    let m := n * (n - 1) / 2
    (n - 2) + (m + 3 - 2 * n) + 1 + (n - 2) = m := by
  dsimp only
  have hm : (2 * k) * (2 * k - 1) / 2 = k * (2 * k - 1) := by
    rw [Nat.mul_assoc 2 k (2 * k - 1), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hm]
  cases k with
  | zero => omega
  | succ a =>
    cases a with
    | zero => omega
    | succ b =>
      cases b with
      | zero => decide
      | succ c =>
        have hge : 4 * (c + 1 + 1 + 1) ≤ (c + 1 + 1 + 1) * (2 * (c + 1 + 1 + 1) - 1) := by
          calc
            4 * (c + 1 + 1 + 1) = (c + 1 + 1 + 1) * 4 := Nat.mul_comm _ _
            _ ≤ (c + 1 + 1 + 1) * (2 * (c + 1 + 1 + 1) - 1) := Nat.mul_le_mul_left _ (by omega)
        omega
