-- Prove2me | Theorems.hex_1f.hex_e2.Thm_DaviesMFHeis_lemma_D_4
-- name    : DaviesMFHeis.lemma_D_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:49.809239+00:00
-- url     : https://prove2.me/theorems/1fe2fc19-59c7-5bd5-8f2d-11ff536577a0
-- title:
--   Lemma D.4 — $\pi(s)\sim\frac{n^{1/2}}{Z_\beta}g_\beta(x_s)e^{-nf_\beta(x_s)}$, uniformly in $\beta$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Lemma D.4.** Let $\pi(s)=\mathrm{Tr}[\Pi_s\rho]=Z_\beta^{-1}e^{(\beta/n)s(s+1)}\dim\Pi_s$ and $Z_\beta=\mathrm{Tr}\,e^{-\beta H}$ (Eq. (D.8)). There are constants $0<c\le C$, independent of $s$, $n$ and $\beta$, such that for every $\beta\ge0$, $n\ge2$ and $s\in\mathcal S$, with $x_s=2s/n$,
--
--   $$c\,\frac{n^{1/2}}{Z_\beta}g_\beta(x_s)e^{-nf_\beta(x_s)}\ \le\ \pi(s)\ \le\ C\,\frac{n^{1/2}}{Z_\beta}g_\beta(x_s)e^{-nf_\beta(x_s)},$$
--
--   $$f_\beta(x)=-\frac\beta4x^2-H_b\Big(\frac{1+x}2\Big),\qquad g_\beta(x)=\frac{(x+n^{-1})^2}{(1-x^2+4n^{-1})^{1/2}}e^{(\beta/2)x}.$$
--
--   This is the starting point of the Laplace-method tail bounds of Appendix D.
--
--   Differences from the source:
--   - encoding: π(s) = e^{(β/n)s(s+1)} dim Π_s / Z_β (Eq. (D.8)) → π(s) = Re Tr[Π_s ρ], ρ the Gibbs state of −S²_tot/n; reason: equal by Proposition 2.3; (D.8) is the formula for the corrected H
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma D.4, p. 38

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_ab.hex_8c.Def_DaviesMFHeis_Laplace

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma D.4** (p. 38). There are constants `0 < c ≤ C` independent of `s`, `n` and `β` such that
for all `β ≥ 0`, `n ≥ 2`, `s ∈ S`: `π(s) ∼ (n^{1/2}/Z_β) g_β(x_s) e^{−n f_β(x_s)}`, `x_s = 2s/n`. -/
theorem lemma_D_4 :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ β : ℝ, 0 ≤ β → ∀ n : ℕ, 2 ≤ n → ∀ s ∈ spins n,
      c * (Real.sqrt n / partition β n * gBeta β n (2 * s / n) *
          Real.exp (-(n * fBeta β (2 * s / n)))) ≤ piS β n s ∧
      piS β n s ≤ C * (Real.sqrt n / partition β n * gBeta β n (2 * s / n) *
          Real.exp (-(n * fBeta β (2 * s / n)))) := by sorry

end DaviesMFHeis
