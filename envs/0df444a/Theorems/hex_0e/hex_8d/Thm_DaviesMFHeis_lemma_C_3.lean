-- Prove2me | Theorems.hex_0e.hex_8d.Thm_DaviesMFHeis_lemma_C_3
-- name    : DaviesMFHeis.lemma_C_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:55.542788+00:00
-- url     : https://prove2.me/theorems/0e8d82e9-5ee1-5967-b578-bed6cb73cc40
-- title:
--   Lemma C.3 — the coarse-grained generator is tridiagonal: $L_{s,s'}=0$ unless $|s-s'|\le1$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Lemma C.3 ($L$ is tridiagonal).** For $\beta\ge0$, $n\ge1$ and spins $s,s'\in\mathcal S$, let
--
--   $$L_{s,s'}=\frac{\mathrm{Tr}[\Pi_{s'}\,\mathcal L_{\rm loc}(\Pi_s)]}{\mathrm{Tr}[\Pi_{s'}]}$$
--
--   (Eq. (3.23)). Then $L_{s,s'}=0$ whenever $s'\notin\{s-1,s,s+1\}$.
--
--   So the restriction of $\mathcal L_{\rm loc}$ to $\mathcal A^{(0)}$ is a birth–death chain on the spins.
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma C.3, p. 34

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma C.3** (p. 34). `L_{s,s'} = 0` if `s' ∉ {s − 1, s, s + 1}`. -/
theorem lemma_C_3 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (s s' : ℝ) (hs : s ∈ spins n)
    (hs' : s' ∈ spins n) (h1 : s' ≠ s - 1) (h2 : s' ≠ s) (h3 : s' ≠ s + 1) :
    Lcg β n s s' = 0 := by sorry

end DaviesMFHeis
