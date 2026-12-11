-- Prove2me | Theorems.hex_15.hex_59.Thm_DaviesMFHeis_corollary_D_3
-- name    : DaviesMFHeis.corollary_D_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:42.263703+00:00
-- url     : https://prove2.me/theorems/15590126-c462-5850-bc43-1b97c7aed0bc
-- title:
--   Corollary D.3 — the coarse-grained generator has gap $\Omega(1)$ for $\beta\ne2$ and $\Omega(n^{-1/2})$ at $\beta=2$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Corollary D.3.** Let $L=(L_{s,s'})_{s,s'\in\mathcal S}$ be the coarse-grained Pauli master equation generator of Eq. (3.23). Then
--
--   1. for every $\beta\ge0$, $\beta\ne2$, there is $c>0$ with $\mathrm{gap}(L)\ge c$ for all $n\ge1$;
--   2. there is $c>0$ with $\mathrm{gap}(L)\ge c\,n^{-1/2}$ for all $n\ge1$ at $\beta=2$.
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - reading: Θ(·)/Ω(·)/O(·) as functions of n at fixed β → constants chosen after β (depending on β only) and before n, valid for every n ≥ 1; reason: the paper's convention (p. 3; footnote 10, p. 14); each gap is positive and finite for fixed n, so a bound for large n extends to all n by adjusting the constant
--   - encoding: gap = smallest nonzero eigenvalue of −L (p. 6) → gap valued in EReal: the infimum of −Re μ over the nonzero eigenvalues μ of L (⊤ if there is none); reason: the eigenvalues of the KMS self-adjoint generators are real, so −Re μ is the eigenvalue of −L; EReal only fixes the value on an empty set
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Corollary D.3, p. 38

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Corollary D.3** (p. 38). For the coarse-grained generator `L = (L_{s,s'})_{s,s' ∈ S}`:
`gap(L) = Ω(1)` for `β ≠ 2` and `Ω(n^{−1/2})` for `β = 2` (constants depending on `β`, valid for
every `n ≥ 1`). -/
theorem corollary_D_3 :
    (∀ β : ℝ, 0 ≤ β → β ≠ 2 → ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (c : EReal) ≤ matGap (LcgMat β n)) ∧
    (∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ((c * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : EReal) ≤ matGap (LcgMat 2 n)) := by sorry

end DaviesMFHeis
