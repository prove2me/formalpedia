-- Prove2me | Theorems.hex_47.hex_48.Thm_SublinearPauli_Fidelity_pauli_parseval
-- name    : SublinearPauli.Fidelity.pauli_parseval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:56.612247+00:00
-- url     : https://prove2.me/theorems/4748528d-1c20-524c-86c5-b9258f7ed91f
-- title:
--   Parseval identity for Pauli coefficients
-- statement:
--   Let $N\ge 0$, $d=2^N$, and let $A,B$ be Hermitian $d\times d$ complex matrices. For a Pauli word $Q\in\{I,X,Y,Z\}^{\otimes N}$ write $\hat A(Q)=\operatorname{Tr}(AQ)/\sqrt d$ for the normalized Pauli coefficient (real, since $A$ and $Q$ are Hermitian). Then
--
--   $$\sum_{Q\in\{I,X,Y,Z\}^{N}}\hat A(Q)\,\hat B(Q)=\operatorname{Tr}(AB).$$
--
--   This is the identity $\langle\rho,\sigma\rangle=\operatorname{Tr}[\rho\sigma]=\sum_Q\hat\rho(Q)\hat\sigma(Q)$ used throughout the paper; with $A=B=\rho$ it gives $\|\rho\|_2^2=\|\hat\rho\|_2^2$.
--
--   **Formalization Note** The coefficient is `coeff`, the real part of $\operatorname{Tr}(A W_Q)/\sqrt{2^N}$ with the published four Pauli matrices; the right side is the real part of the trace.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, §4.1, p.8 (display after Observation 2)

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear

namespace SublinearPauli.Fidelity

/-- Parseval identity for normalized Pauli coefficients (§4.1, p.8): for Hermitian `A, B`,
`Σ_Q Â(Q) B̂(Q) = Tr[A B]`. -/
theorem pauli_parseval {N : ℕ} (A B : Op N) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∑ Q : PauliString N, coeff A Q * coeff B Q = (A * B).trace.re := by sorry

end SublinearPauli.Fidelity
