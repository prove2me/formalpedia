-- Prove2me | Theorems.hex_13.hex_9c.Thm_CityQOTP_qotp_private
-- name    : CityQOTP.qotp_private
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:44.328723+00:00
-- url     : https://prove2.me/theorems/139cce28-8e69-59c0-b4c5-df7e8fa9db44
-- title:
--   The quantum one-time pad with $2n$ key bits is a private quantum channel
-- statement:
--   (AMTW00, Theorem 4.1.) For every $n\ge 0$, $\mathrm{QOTP}_n$ is valid and perfectly private with output $2^{-n}\cdot 1$.
-- source:
--   Ambainis–Mosca–Tapp–de Wolf, Private quantum channels, FOCS 2000, https://arxiv.org/abs/quant-ph/0003101, Theorem 4.1

import Mathlib
import Definitions.hex_fa.hex_16.Def_CityQOTP

namespace CityQOTP

open scoped BigOperators Matrix ComplexOrder

/-- **The quantum one-time pad is a private quantum channel** (AMTW00 Theorem 4.1; BR00
Section 4). With a uniform key of `2n` bits and the Pauli operators `X^a Z^b` as encryption
unitaries, every `n`-qubit density matrix is encrypted to the maximally mixed state
`1 / 2^n`. -/
theorem qotp_private (n : ℕ) :
    (qotp n).IsValid ∧
      (qotp n).IsPrivate (((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
  sorry

end CityQOTP
