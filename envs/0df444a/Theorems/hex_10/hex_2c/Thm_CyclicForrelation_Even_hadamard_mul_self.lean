-- Prove2me | Theorems.hex_10.hex_2c.Thm_CyclicForrelation_Even_hadamard_mul_self
-- name    : CyclicForrelation.Even.hadamard_mul_self
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-11-27T17:08:04.608457+00:00
-- url     : https://prove2.me/theorems/102c8bba-f6ad-4c1a-b312-bd9503766f06
-- title:
--   The normalized Hadamard matrix is an involution: $H^{\otimes n}H^{\otimes n}=I$
-- statement:
--   Let $N=2^n$ and let $H^{\otimes n}$ be the normalized Hadamard matrix on $\mathbb F_2^n$,
--   $$H^{\otimes n}(x,y)=N^{-1/2}(-1)^{x\cdot y}.$$
--   Then
--   $$H^{\otimes n}H^{\otimes n}=I .$$
--   Equivalently, $\sum_{y\in\mathbb F_2^n}(-1)^{(x+z)\cdot y}=N\,[x=z]$ (orthogonality of the characters of $\mathbb F_2^n$). The matrix is real and symmetric, so this also says it is orthogonal. The fact is used throughout the paper, for instance in deducing $W=\sigma I$ in Proposition 3 and in the doubly-stochastic argument of Claim 11.
-- source:
--   Zhang–Shao, Exponential Quantum–Classical Query Separations for Cyclic Forrelation (STOC 2027 submission 333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf; arXiv:2610.41694), Section 1 (definition of U = H^{⊗n}, Eq. (2), p. 3) and its use in Proposition 3, p. 11.

import Definitions.hex_65.hex_d1.Def_CyclicForrelation_Even_cyclicTrace

namespace CyclicForrelation.Even

/-- The normalized Hadamard matrix U(x,y) = N^(-1/2) (-1)^(x·y) squares to the identity. -/
theorem hadamard_mul_self (n : ℕ) :
    hadamard n * hadamard n = (1 : Matrix (Cube n) (Cube n) ℝ) := by sorry

end CyclicForrelation.Even
