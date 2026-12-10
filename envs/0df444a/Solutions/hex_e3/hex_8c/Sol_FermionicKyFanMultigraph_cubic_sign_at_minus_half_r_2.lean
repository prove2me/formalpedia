-- Prove2me | solution 2 for FermionicKyFanMultigraph.cubic_sign_at_minus_half_r
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:42:52.141948+00:00
-- url     : https://prove2.me/submissions/b18b8fad-c02d-49b3-8978-a9ca03d6c6da

import Definitions.hex_b5.hex_e0.Def_FermionicKyFanMultigraph_9178DD
import Theorems.hex_8e.hex_5f.Thm_FermionicKyFanMultigraph_int_sq_nonneg

open FermionicKyFanMultigraph

theorem solution (r a : Int) (hr : 2 ≤ r) (ha : 1 ≤ a) :
    0 < 5 * a * r * r - 2 * a * r + a - 4 * r * r + 4 * r := by
  have hid : 5 * a * r * r - 2 * a * r + a - 4 * r * r + 4 * r
      = (a - 1) * (r * (5 * r - 2) + 1) + (r * r + 2 * r + 1) := by grind
  rw [hid]
  have h1 : 0 ≤ r * (5 * r - 2) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (a - 1) * (r * (5 * r - 2) + 1) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ r * r := int_sq_nonneg r
  omega
