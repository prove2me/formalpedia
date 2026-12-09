-- Prove2me | solution 1 for DistanceLaplacianCritical.hamming_dvd_step2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:07:56.266211+00:00
-- url     : https://prove2.me/submissions/3d886555-a258-4b92-85fb-b2d8fe80842d

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem solution (d q : Nat) (hd : 2 ≤ d) :
    d * (q - 1) * q ∣ hammingT d q := by
  unfold hammingT
  have hexp : q ^ (d - 1) = q * q ^ (d - 2) := by
    have h1 : d - 1 = (d - 2) + 1 := by omega
    rw [h1, Nat.pow_succ, Nat.mul_comm]
  rw [hexp, ← Nat.mul_assoc]
  exact Nat.dvd_mul_right (d * (q - 1) * q) (q ^ (d - 2))
