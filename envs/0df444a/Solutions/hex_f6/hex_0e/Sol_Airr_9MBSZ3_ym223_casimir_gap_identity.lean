-- Prove2me | solution 1 for Airr_9MBSZ3.ym223_casimir_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:01:35.805465+00:00
-- url     : https://prove2.me/submissions/38961fd7-1f24-4a9c-b266-c63b54ce9840

import Theorems.hex_b4.hex_2a.Thm_Airr_9MBSZ3_add_comm_z
import Theorems.hex_d4.hex_94.Thm_Airr_9MBSZ3_add_sub_cancel_z

open Airr_9MBSZ3

theorem solution (m r : Nat) :
    let k := m + 2
    let N := k + r + 1
    k * (N - k) + k * (k - 1) = k * (N - 1) := by
  dsimp only
  rw [← Nat.mul_add]
  have h1 : (m + 2) + r + 1 - (m + 2) = r + 1 := by
    have heq : (m + 2) + r + 1 = (r + 1) + (m + 2) := by
      calc
        (m + 2) + r + 1 = (m + 2) + (r + 1) := Nat.add_assoc _ _ _
        _ = (r + 1) + (m + 2) := add_comm_z _ _
    rw [heq]
    exact add_sub_cancel_z (r + 1) (m + 2)
  have h2 : (m + 2) + r + 1 - 1 = (r + 1) + (m + 1) := by
    have heq : (m + 2) + r + 1 = ((r + 1) + (m + 1)) + 1 := by
      calc
        (m + 2) + r + 1 = ((m + 1) + 1) + r + 1 := rfl
        _ = ((m + 1) + (1 + r)) + 1 := congrArg (· + 1) (Nat.add_assoc (m + 1) 1 r)
        _ = ((m + 1) + (r + 1)) + 1 := congrArg (fun t => ((m + 1) + t) + 1) (add_comm_z 1 r)
        _ = ((r + 1) + (m + 1)) + 1 := congrArg (· + 1) (add_comm_z (m + 1) (r + 1))
    rw [heq]
    rfl
  have h3 : (m + 2) - 1 = m + 1 := rfl
  rw [h1, h2, h3]
