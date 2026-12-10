-- Prove2me | solution 1 for AirrF40EseCriticalDimension.n9_boundary_layer_rational_certificates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:49:08.402406+00:00
-- url     : https://prove2.me/submissions/fbce368b-4c6e-4c2b-9633-06e040947202

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem solution (M : Nat) (hM : M ≥ 1) :
    1 + M * M + (M + 1) * (M + 1) + (M + 2) * (M + 2) < 3 * (M + 2) * (M + 2) ∧
    54 * 54 < 30 * 10 * 10 ∧
    343 * 12 > 29 * 121 := by
  have h1 : 1 + M * M + (M + 1) * (M + 1) + (M + 2) * (M + 2) < 3 * (M + 2) * (M + 2) := by
    have e1 : (M + 1) * (M + 1) = M * M + 2 * M + 1 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    have e2 : (M + 2) * (M + 2) = M * M + 4 * M + 4 := by
      rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
    have e3 : 3 * (M + 2) * (M + 2) = 3 * (M * M) + 12 * M + 12 := by
      rw [Nat.mul_assoc, e2, Nat.mul_add, Nat.mul_add]; omega
    rw [e1, e2, e3]
    omega
  exact ⟨h1, by omega, by omega⟩
