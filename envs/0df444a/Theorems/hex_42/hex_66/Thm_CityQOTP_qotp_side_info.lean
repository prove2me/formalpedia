-- Prove2me | Theorems.hex_42.hex_66.Thm_CityQOTP_qotp_side_info
-- name    : CityQOTP.qotp_side_info
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:44.054093+00:00
-- url     : https://prove2.me/theorems/4266f03f-40ae-5cf3-b05f-b1805b32a89e
-- title:
--   The quantum one-time pad is private against side information
-- statement:
--   For every $n\ge 0$, every finite set $R$ and every operator $M$ on $\mathbb{C}^{\{0,1\}^n}\otimes\mathbb{C}^R$,
--
--   $$\frac1{4^n}\sum_{a,b\in\{0,1\}^n}(X^aZ^b\otimes 1_R)\,M\,(X^aZ^b\otimes 1_R)^\dagger=\frac{1}{2^n}\otimes\operatorname{tr}_AM ,$$
--
--   where $A$ denotes the $n$-qubit register.
-- source:
--   Ambainis–Mosca–Tapp–de Wolf, Private quantum channels, FOCS 2000, https://arxiv.org/abs/quant-ph/0003101, Theorem 4.1 (remark in the proof)

import Mathlib
import Definitions.hex_fa.hex_16.Def_CityQOTP

namespace CityQOTP

open scoped BigOperators Matrix ComplexOrder

/-- **Quantum one-time pad with side information** (AMTW00 Theorem 4.1, whose proof notes that
the qubit may be entangled with other qubits). For every finite register `R` and every operator
`M` on `n` qubits `⊗ R`, applying a uniformly random Pauli operator to the `n` qubits gives
`(1 / 2^n) ⊗ tr_A M`: the ciphertext is maximally mixed and in tensor product with the reduced
operator on `R`. -/
theorem qotp_side_info {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (M : Matrix ((Fin n → Bool) × R) ((Fin n → Bool) × R) ℂ) :
    ((4 : ℂ) ^ n)⁻¹ • ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        tensL (pauli a b) * M * (tensL (pauli a b))ᴴ
      = tens (((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) (ptrA M) := by
  sorry

end CityQOTP
