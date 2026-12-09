-- Prove2me | solution 1 for MobiusLadderKPowerCore.thm2_mobius_gp_bounds_and_transmission
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:28:12.379196+00:00
-- url     : https://prove2.me/submissions/b2b4b799-48fa-4899-a693-ccbd0be53ce5

import Definitions.hex_72.hex_2f.Def_MobiusLadderKPowerCore_9X0TCH

open MobiusLadderKPowerCore MobiusLadderKPowerCore.Mat2

theorem solution (n k : Nat) (hk : 1 ≤ k) (hn : k + 2 ≤ n) :
    let L := (n - 2 + k) / (2 * k)
    let M := 2 * L * k + 1
    1 ≤ L ∧ 3 ≤ M ∧ M ≤ 2 * n - 3 ∧ M % 2 = 1 ∧
    (∀ m : Nat, (2 * (m * m) + 2 * m - 1 : Int) % 2 = 1 ∧
                (2 * (m * m) + 4 * m + 1 : Int) % 2 = 1) := by
  dsimp only
  have h2k : 2 * k ≤ n - 2 + k := by omega
  have hL1 : 1 ≤ (n - 2 + k) / (2 * k) := Nat.div_pos h2k (by omega)
  have h2Lk : 2 * ((n - 2 + k) / (2 * k)) * k ≤ n - 2 + k := by
    have hmul : (n - 2 + k) / (2 * k) * (2 * k) ≤ n - 2 + k := Nat.div_mul_le_self _ _
    have hcomm : 2 * ((n - 2 + k) / (2 * k)) * k = (n - 2 + k) / (2 * k) * (2 * k) := by
      rw [Nat.mul_comm 2 ((n - 2 + k) / (2 * k)), Nat.mul_assoc, Nat.mul_comm 2 k]
    omega
  have hEven : 2 * ((n - 2 + k) / (2 * k)) * k = 2 * (((n - 2 + k) / (2 * k)) * k) := by
    rw [Nat.mul_assoc]
  refine ⟨hL1, ?_, ?_, ?_, ?_⟩
  · have hLk : 1 ≤ (n - 2 + k) / (2 * k) * k := Nat.mul_pos hL1 hk
    omega
  · omega
  · rw [hEven]; omega
  · intro m
    constructor <;> omega
