-- Prove2me | solution 2 for NDLEnergy.kantorovich_interval_quadratic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:02:59.409465+00:00
-- url     : https://prove2.me/submissions/fb4f71c0-127e-4815-aeb0-771c9a613541

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem solution (D d : Int) :
    (D + 1) * d - D - d * d = (D - d) * (d - 1) ∧
      (1 ≤ d → d ≤ D → 0 ≤ (D + 1) * d - D - d * d) := by
  have hid : (D + 1) * d - D - d * d = (D - d) * (d - 1) := by
    have e1 : (D + 1) * d = D * d + d := by rw [Int.add_mul, Int.one_mul]
    have e2 : (D - d) * (d - 1) = D * d - D - d * d + d := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
      omega
    omega
  constructor
  · exact hid
  · intro h1 h2
    rw [hid]
    have a : 0 ≤ D - d := by omega
    have b : 0 ≤ d - 1 := by omega
    exact Int.mul_nonneg a b
