-- Prove2me | Theorems.hex_2a.hex_88.Thm_QObliqueEig_lemma_11
-- name    : QObliqueEig.lemma_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:27.984092+00:00
-- url     : https://prove2.me/theorems/2a883152-fb4f-5205-b6bb-4b9f26c79c36
-- title:
--   Lemma 11 — continuous Fourier coefficients of the resolvent: A_in^k, Π_in, −A_out^k
-- statement:
--   Let $A$ have no eigenvalue on the unit circle, Riesz projector $\Pi_{\rm in}$ (37), $\Pi_{\rm out}=I-\Pi_{\rm in}$, $A_{\rm in}=A\Pi_{\rm in}$. The coefficients (67) are $C_k=A_{\rm in}^k$ for $k\ge1$, $C_0=\Pi_{\rm in}$, and $C_{-k}=-A_{\rm out}^{-k}$ for $k\ge1$, where $A_{\rm out}^{-1}=(A\Pi_{\rm out}+\Pi_{\rm in})^{-1}\Pi_{\rm out}$ is the inverse of $A_{\rm out}$ on $\mathcal H_{\rm out}$ extended by zero on $\mathcal H_{\rm in}$.
--
--   Differences from the source:
--   - encoding: A_out^k for k ≤ −1, a power of the inverse of A_out on H_out extended by zero on H_in → outInv A Π ^ (−k) with outInv A Π = (A(I − Π) + Π)⁻¹(I − Π); reason: A(I − Π) + Π is invertible (A on H_out, I on H_in); this is the source's operator
-- source:
--   arXiv:2609.40254v1, Lemma 11, p. 26

import Mathlib
import Definitions.hex_78.hex_9d.Def_QObliqueEig_Core

set_option autoImplicit false

open scoped Matrix

namespace QObliqueEig

/-- **Lemma 11** (Continuous Fourier transform of matrix resolvent; arXiv:2609.40254v1, p. 26).
For `A` with no eigenvalue on the unit circle, Riesz projector `Π_in` (37), `Π_out = I − Π_in`,
`A_in = AΠ_in`, the coefficients (67) are (72): `C_k = A_in^k` for `k ≥ 1`, `C_0 = Π_in`, and
`C_k = −A_out^k` for `k ≤ −1`, where `A_out^{−j} = ((AΠ_out + Π_in)⁻¹Π_out)^j` is the `j`-th power of
the inverse of `A_out` on `H_out`, extended by zero on `H_in`. -/
theorem lemma_11 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : NoUnitEig A) :
    (∀ k : ℕ, 1 ≤ k → fourierRes A k = (A * rieszCircle A) ^ k) ∧
    fourierRes A 0 = rieszCircle A ∧
    (∀ k : ℕ, 1 ≤ k → fourierRes A (-(k : ℤ)) = -(outInv A (rieszCircle A)) ^ k) := by sorry

end QObliqueEig
