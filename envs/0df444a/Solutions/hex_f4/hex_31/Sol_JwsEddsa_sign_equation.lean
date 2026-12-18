-- Prove2me | solution 1 for JwsEddsa.sign_equation
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:40:16.614277+00:00
-- url     : https://prove2.me/submissions/57f5ec7a-f3e9-47c1-8ce8-2cfd10c8a7d4

import Mathlib
import Definitions.hex_a6.hex_d8.Def_JwsEddsa

open JwsEddsa

/-- Reducing the scalar modulo `L` does not change `[·]B` when `L • B = 0`. -/
theorem solution {G : Type} [AddCommGroup G] (B : G) (L r k s : ℕ) (hLB : L • B = 0) :
    scalarS L r k s • B = r • B + k • (s • B) := by
  have h1 : (r + k * s) • B = scalarS L r k s • B := by
    have hdm : L * ((r + k * s) / L) + (r + k * s) % L = r + k * s := Nat.div_add_mod _ _
    calc (r + k * s) • B
        = (L * ((r + k * s) / L) + (r + k * s) % L) • B := by rw [hdm]
      _ = ((r + k * s) / L) • (L • B) + scalarS L r k s • B := by
          rw [add_nsmul, mul_nsmul]; rfl
      _ = scalarS L r k s • B := by rw [hLB, smul_zero, zero_add]
  rw [← h1, add_nsmul, mul_comm k s, mul_nsmul]
