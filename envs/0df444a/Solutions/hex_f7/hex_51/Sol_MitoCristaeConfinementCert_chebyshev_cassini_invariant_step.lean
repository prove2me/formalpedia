-- Prove2me | solution 1 for MitoCristaeConfinementCert.chebyshev_cassini_invariant_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:38:59.390164+00:00
-- url     : https://prove2.me/submissions/1cd76249-b832-4c47-ac4a-2bdabe7148eb

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution (x u_prev u_curr : Int)
    (hInv : u_curr * u_curr - u_prev * (2 * x * u_curr - u_prev) = 1) :
    let u_next := 2 * x * u_curr - u_prev
    let u_next2 := 2 * x * u_next - u_curr
    u_next * u_next - u_curr * u_next2 = 1 := by
  intro u_next u_next2
  have hDiff : u_next * u_next - u_curr * u_next2
      = u_curr * u_curr - u_prev * u_next := by
    have hA : u_next * u_next = (2 * x * u_curr) * u_next - u_prev * u_next :=
      Int.sub_mul (2 * x * u_curr) u_prev u_next
    have hB : u_curr * u_next2 = u_curr * (2 * x * u_next) - u_curr * u_curr :=
      Int.mul_sub u_curr (2 * x * u_next) u_curr
    have hc : (2 * x * u_curr) * u_next = u_curr * (2 * x * u_next) := by
      calc (2 * x * u_curr) * u_next
          = (u_curr * (2 * x)) * u_next := by rw [Int.mul_comm (2 * x) u_curr]
        _ = u_curr * (2 * x * u_next) := Int.mul_assoc u_curr (2 * x) u_next
    rw [hA, hB, hc]
    omega
  rw [hDiff]
  exact hInv
