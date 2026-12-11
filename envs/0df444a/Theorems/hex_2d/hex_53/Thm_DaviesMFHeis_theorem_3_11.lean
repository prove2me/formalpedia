-- Prove2me | Theorems.hex_2d.hex_53.Thm_DaviesMFHeis_theorem_3_11
-- name    : DaviesMFHeis.theorem_3_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:52.504305+00:00
-- url     : https://prove2.me/theorems/2d534781-b8cc-5a66-8fa0-29bc321e7402
-- title:
--   Theorem 3.11 — $-\mathcal L_{\rm loc}|_{\mathcal A^{(\ell)}}\ge \Omega(n^{-1})$ for $\beta\ge2$, $\ell\ge1$ (corrected: sign of $\mathcal L_{\rm loc}$; $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Theorem 3.11 (low-temperature lower bound on $\mathcal A^{(\ell)}$).** There is a constant $c>0$ such that for every $\beta\ge2$, every $n\ge1$, every integer $1\le\ell\le n$ and every $O\in\mathcal A^{(\ell)}$,
--
--   $$\langle O,-\mathcal L_{\rm loc}(O)\rangle_\rho\ \ge\ \frac cn\,\|O\|_\rho^2 .$$
--
--   Together with the bounds on $\mathcal A^{(0)}$ and on $\mathrm{comm}(S_n)^{\perp_\rho}$ it gives the $\Omega(n^{-1})$ lower bound of Theorem 1.1 at low temperature.
--
--   Differences from the source:
--   - correction: 'L_loc|_{A^(ℓ)} ≥ Ω(n^{−1})·1' (Eq. (3.30)) → ⟨O, −L_loc(O)⟩_ρ ≥ (c/n)‖O‖²_ρ (the operator −L_loc); reason: L_loc ≤ 0, so the printed inequality cannot hold on a nonzero space; the theorem's text ('bounded away from zero') and its proof via 0 ≤ −(1/n)L_{su(2)} ≤ −L_loc (Proposition 3.13) concern −L_loc
--   - generalization: Ω(n^{−1}) for fixed β ≥ 2 → one constant c for all β ≥ 2; reason: the proof (Propositions 3.12, 3.13) gives c = 1 for every β; fixing β specializes it
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - encoding: A^(ℓ) = spin-ℓ isotypic component of comm(S_n) (Eq. (3.14)) → A^(ℓ) = comm(S_n) ∩ ker(−2L_{su(2)} − ℓ(ℓ+1)); A^(ℓ,q) adds the q-eigenspace of ad_{S^Z_tot}; reason: the Casimir −2L_{su(2)} acts as ℓ(ℓ+1) exactly on the spin-ℓ component ((A.18)–(A.21), p. 30), and ℓ ↦ ℓ(ℓ+1) is injective on ℕ
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Theorem 3.11, p. 15

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Theorem 3.11** (p. 15), with the sign corrected (`−L_loc`): there is `c > 0` such that for all
`β ≥ 2`, `n ≥ 1`, `1 ≤ ℓ ≤ n` and `O ∈ A^(ℓ)`, `⟨O, −L_loc(O)⟩_ρ ≥ (c/n) ‖O‖²_ρ`. -/
theorem theorem_3_11 :
    ∃ c > (0 : ℝ), ∀ β : ℝ, 2 ≤ β → ∀ n : ℕ, 1 ≤ n → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ n →
      ∀ O ∈ Asec n ℓ, c / n * kmsNormSq β O ≤ dirichlet β (Lloc β n) O := by sorry

end DaviesMFHeis
