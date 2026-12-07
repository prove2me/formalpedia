-- Prove2me | Theorems.hex_42.hex_eb.Thm_QCatCVQC_lemma_5
-- name    : QCatCVQC.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:47.862484+00:00
-- url     : https://prove2.me/theorems/42ebe958-c876-5de6-bfeb-ce7c9ca7296a
-- title:
--   Lemma 5 — $|{-Y}\rangle$ is a $J$-eigenstate
-- statement:
--   With $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ and $|\mp Y\rangle=(|0\rangle\mp i|1\rangle)/\sqrt2$:
--
--   $$J|{-Y}\rangle=i|{-Y}\rangle,\qquad J|{+Y}\rangle=-i|{+Y}\rangle.$$
--
--   This is the identity that makes the real encoding simulate the complex phase of the $T$ gate.
--
--   Differences from the source: none.
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 70 (PDF 73), Lemma 5

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

/-- **Lemma 5 (`|−Y⟩` is a `J`-eigenstate)** (arXiv:2602.09282v2, p. 70, PDF 73).
`J|−Y⟩ = i|−Y⟩` and `J|+Y⟩ = −i|+Y⟩`, `J = [[0, −1], [1, 0]]`, `|∓Y⟩ = (|0⟩ ∓ i|1⟩)/√2`. -/
theorem lemma_5 : matJ *ᵥ minusY = Complex.I • minusY ∧ matJ *ᵥ plusY = (-Complex.I) • plusY := by sorry

end QCatCVQC
