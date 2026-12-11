-- Prove2me | Theorems.hex_48.hex_90.Thm_DaviesMFHeis_proposition_3_8
-- name    : DaviesMFHeis.proposition_3_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:22.215785+00:00
-- url     : https://prove2.me/theorems/489003e2-2cbf-5589-9260-2446a603d0be
-- title:
--   Proposition 3.8 — $-\mathcal L_{S_n}\le-c_1e^{\beta c_2}\mathcal L_{\rm loc}$ for graphs of fixed degree (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Proposition 3.8 ($\mathcal L_{\rm loc}$ simulates $\mathcal L_{S_n}$).** For every degree $d$ there are constants $c_1,c_2>0$, independent of $n$ and $\beta$, such that for every $\beta\ge0$, $n\ge1$, every $d$-regular graph $G$ on $[n]$ and every $X$,
--
--   $$\langle X,-\mathcal L_{S_n}(X)\rangle_\rho\ \le\ c_1e^{\beta c_2}\,\langle X,-\mathcal L_{\rm loc}(X)\rangle_\rho .$$
--
--   With Proposition 3.7 it gives Theorem 3.5.
--
--   Differences from the source:
--   - generalization: L_{S_n} of the O(1)-regular family of Fact 3.6, 'universal' c₁, c₂ → every d-regular graph, c₁, c₂ depending only on the degree d; reason: the family of Fact 3.6 has a fixed degree, so the printed constants are those for its d; Proposition E.3 gives the dependence c₁d
--   - reading: β ∈ R⁺ → β ≥ 0; reason: the standing range of the paper (Theorem 1.1: 'Fix an inverse temperature β ≥ 0'); the statement at β = 0 is included
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Proposition 3.8, p. 13

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Proposition 3.8** (p. 13), for graphs of a fixed degree `d` (the `O(1)`-regular family of
Fact 3.6): there are `c₁, c₂ > 0`, independent of `n` and `β`, such that for every `β ≥ 0` and every
`d`-regular graph `G`, `−L_{S_n} ≤ −c₁ e^{βc₂} L_loc` as KMS quadratic forms. -/
theorem proposition_3_8 (d : ℕ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ β : ℝ, 0 ≤ β → ∀ n : ℕ, 1 ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree d →
        ∀ X : Op n, dirichlet β (LSn G) X ≤
          c₁ * Real.exp (β * c₂) * dirichlet β (Lloc β n) X := by sorry

end DaviesMFHeis
