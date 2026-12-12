-- Prove2me | solution 1 for WalshScramble.walsh_xorPerm_equivariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:36:54.330539+00:00
-- url     : https://prove2.me/submissions/180ab84a-6f71-4a15-8cb9-1f9f95124818

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT
import Theorems.hex_aa.hex_64.Thm_WalshScramble_sumInt_congr
import Theorems.hex_1a.hex_4d.Thm_WalshScramble_sumInt_const_mul
import Theorems.hex_d5.hex_67.Thm_WalshScramble_sumInt_xor_perm
import Theorems.hex_a3.hex_9d.Thm_WalshScramble_testBit_xor_sign

open WalshScramble

theorem solution (k j τ : Nat) (hτ : τ < 2 ^ k) (x : Nat → Bool) :
    walshForm k j (xorPerm τ x) = walshChar j τ * walshForm k j x := by
  unfold walshForm xorPerm
  have h1 := sumInt_xor_perm k τ hτ (fun α => walshChar j (α ^^^ τ) * bitSign (x α))
  have h2 : sumInt (2 ^ k) (fun α => walshChar j ((α ^^^ τ) ^^^ τ) * bitSign (x (α ^^^ τ))) =
            sumInt (2 ^ k) (fun α => walshChar j α * bitSign (x (α ^^^ τ))) := by
    apply sumInt_congr
    intro α _
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [← h2, h1]
  have h3 : sumInt (2 ^ k) (fun α => walshChar j (α ^^^ τ) * bitSign (x α)) =
            sumInt (2 ^ k) (fun α => walshChar j τ * (walshChar j α * bitSign (x α))) := by
    apply sumInt_congr
    intro α _
    rw [testBit_xor_sign]
    have hcomm : walshChar j α * walshChar j τ = walshChar j τ * walshChar j α := Int.mul_comm _ _
    rw [hcomm, Int.mul_assoc]
  rw [h3, sumInt_const_mul]
