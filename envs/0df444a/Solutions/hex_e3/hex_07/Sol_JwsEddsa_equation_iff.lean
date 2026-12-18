-- Prove2me | solution 1 for JwsEddsa.equation_iff
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:47:37.254588+00:00
-- url     : https://prove2.me/submissions/ec665fec-85f0-4bc8-8f92-1f89dcc9239b

import Mathlib
import Definitions.hex_a6.hex_d8.Def_JwsEddsa

open JwsEddsa

theorem solution {G : Type} [AddCommGroup G] (B : G) (L : ℕ) :
    (∀ r k s : ℕ, scalarS L r k s • B = r • B + k • (s • B)) ↔ L • B = 0 := by
  constructor
  · intro h
    have := h L 0 0
    simp [scalarS] at this
    exact this.symm
  · intro hLB r k s
    have h1 : (r + k * s) • B = scalarS L r k s • B := by
      have hdm : L * ((r + k * s) / L) + (r + k * s) % L = r + k * s := Nat.div_add_mod _ _
      calc (r + k * s) • B
          = (L * ((r + k * s) / L) + (r + k * s) % L) • B := by rw [hdm]
        _ = ((r + k * s) / L) • (L • B) + scalarS L r k s • B := by
            rw [add_nsmul, mul_nsmul]; rfl
        _ = scalarS L r k s • B := by rw [hLB, smul_zero, zero_add]
    rw [← h1, add_nsmul, mul_comm k s, mul_nsmul]
