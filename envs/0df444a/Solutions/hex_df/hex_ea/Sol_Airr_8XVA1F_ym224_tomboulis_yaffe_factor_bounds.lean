-- Prove2me | solution 1 for Airr_8XVA1F.ym224_tomboulis_yaffe_factor_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:42:33.129022+00:00
-- url     : https://prove2.me/submissions/9dccfdec-bd1b-445f-a002-1f335bf13eb2

import Theorems.hex_fe.hex_5c.Thm_Airr_8XVA1F_add_comm_z
import Theorems.hex_43.hex_d3.Thm_Airr_8XVA1F_le_add_right_z
import Theorems.hex_fe.hex_b7.Thm_Airr_8XVA1F_lt_add_succ_z

open Airr_8XVA1F

theorem solution (k : Nat) :
    let N := k + 2
    (N - 1 < N) ∧ (N ≤ 2 * (N - 1)) := by
  dsimp only
  have h1 : (k + 2) - 1 = k + 1 := rfl
  rw [h1]
  refine ⟨lt_add_succ_z (k + 1) 0, ?_⟩
  have h2 : 2 * (k + 1) = (k + 2) + k := by
    calc
      2 * (k + 1) = (k + 1) * 2 := Nat.mul_comm 2 (k + 1)
      _ = (k + 1) * 1 + (k + 1) := rfl
      _ = (0 + (k + 1)) + (k + 1) := rfl
      _ = (k + 1) + (k + 1) := congrArg (· + (k + 1)) (Nat.zero_add (k + 1))
      _ = ((k + 1) + k) + 1 := rfl
      _ = (k + 1) + (k + 1) := rfl
      _ = (k + 1) + (1 + k) := congrArg ((k + 1) + ·) (add_comm_z k 1)
      _ = ((k + 1) + 1) + k := (Nat.add_assoc (k + 1) 1 k).symm
  rw [h2]
  exact le_add_right_z (k + 2) k
