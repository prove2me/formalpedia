-- Prove2me | solution 1 for DistanceLaplacianCore.hypercube_tr_dvd_top_dl
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:01:40.65858+00:00
-- url     : https://prove2.me/submissions/44819608-dcd6-4714-a6b5-1df6ddc2820a

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (d : Nat) (hd : 3 ≤ d) :
    (d * 2 ^ (d - 1)) ∣ (d * (d + 1) * 2 ^ (2 * d - 3)) := by
  have hpow : 2 ^ (2 * d - 3) = 2 ^ (d - 1) * 2 ^ (d - 2) := by
    have : 2 * d - 3 = (d - 1) + (d - 2) := by omega
    rw [this, Nat.pow_add]
  rw [hpow]
  refine ⟨(d + 1) * 2 ^ (d - 2), ?_⟩
  calc
    d * (d + 1) * (2 ^ (d - 1) * 2 ^ (d - 2))
        = d * ((d + 1) * (2 ^ (d - 1) * 2 ^ (d - 2))) := by rw [Nat.mul_assoc]
    _ = d * (2 ^ (d - 1) * ((d + 1) * 2 ^ (d - 2))) := by
        rw [← Nat.mul_assoc (d + 1), Nat.mul_comm (d + 1) (2 ^ (d - 1)), Nat.mul_assoc]
    _ = (d * 2 ^ (d - 1)) * ((d + 1) * 2 ^ (d - 2)) := by rw [← Nat.mul_assoc]
