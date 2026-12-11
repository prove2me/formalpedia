-- Prove2me | Theorems.hex_48.hex_66.Thm_DaviesMFHeis_theorem_3_9
-- name    : DaviesMFHeis.theorem_3_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:02.042728+00:00
-- url     : https://prove2.me/theorems/4866d1eb-f101-5c14-b71b-59091cefefad
-- title:
--   Theorem 3.9 — $\mathrm{gap}(\mathcal L_{\rm loc}|_{\mathcal A^{(0)}})=\Omega(1)$ for $\beta\ne2$ and $\Omega(n^{-1/2})$ at $\beta=2$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Theorem 3.9 (the spectral gap of $\mathcal L_{\rm loc}|_{\mathcal A^{(0)}}$).**
--
--   1. For every $\beta\ge0$ with $\beta\ne2$ (both $0\le\beta<2$ and $\beta>2$) there is $c>0$ such that $\mathrm{gap}(\mathcal L_{\rm loc}|_{\mathcal A^{(0)}})\ge c$ for all $n\ge1$.
--   2. At $\beta=2$ there is $c>0$ such that $\mathrm{gap}(\mathcal L_{\rm loc}|_{\mathcal A^{(0)}})\ge c\,n^{-1/2}$ for all $n\ge1$.
--
--   Here $\mathcal A^{(0)}=\mathrm{span}\{\Pi_s\}$ and the gap is the smallest nonzero eigenvalue of $-\mathcal L_{\rm loc}$ on it.
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - reading: Θ(·)/Ω(·)/O(·) as functions of n at fixed β → constants chosen after β (depending on β only) and before n, valid for every n ≥ 1; reason: the paper's convention (p. 3; footnote 10, p. 14); each gap is positive and finite for fixed n, so a bound for large n extends to all n by adjusting the constant
--   - encoding: A^(ℓ) = spin-ℓ isotypic component of comm(S_n) (Eq. (3.14)) → A^(ℓ) = comm(S_n) ∩ ker(−2L_{su(2)} − ℓ(ℓ+1)); A^(ℓ,q) adds the q-eigenspace of ad_{S^Z_tot}; reason: the Casimir −2L_{su(2)} acts as ℓ(ℓ+1) exactly on the spin-ℓ component ((A.18)–(A.21), p. 30), and ℓ ↦ ℓ(ℓ+1) is injective on ℕ
--   - encoding: gap = smallest nonzero eigenvalue of −L (p. 6) → gap valued in EReal: the infimum of −Re μ over the nonzero eigenvalues μ of L (⊤ if there is none); reason: the eigenvalues of the KMS self-adjoint generators are real, so −Re μ is the eigenvalue of −L; EReal only fixes the value on an empty set
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Theorem 3.9, p. 13

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Theorem 3.9** (p. 13). `gap(L_loc|_{A^(0)}) = Ω(1)` for `0 ≤ β < 2` and for `β > 2`, and
`Ω(n^{−1/2})` for `β = 2` (constants depending on `β`, valid for every `n ≥ 1`). -/
theorem theorem_3_9 :
    (∀ β : ℝ, 0 ≤ β → β ≠ 2 → ∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (c : EReal) ≤ gapOn (Lloc β n) (Asec n 0)) ∧
    (∃ c > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ((c * (n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : EReal) ≤ gapOn (Lloc 2 n) (Asec n 0)) := by sorry

end DaviesMFHeis
