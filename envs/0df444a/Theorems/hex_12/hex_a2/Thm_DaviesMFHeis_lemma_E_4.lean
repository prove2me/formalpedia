-- Prove2me | Theorems.hex_12.hex_a2.Thm_DaviesMFHeis_lemma_E_4
-- name    : DaviesMFHeis.lemma_E_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:02.311112+00:00
-- url     : https://prove2.me/theorems/12a2a22a-ab4e-5e73-a95f-1f6659559299
-- title:
--   Lemma E.4 — $\|e^{zH}Ae^{-zH}\|\le3e^{|z|\Omega}\|A\|$ for single-site $A$ (corrected: factor $\|A\|$; $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Lemma E.4 (convergence of complex-time evolution in the Heisenberg model), corrected.** Let $n\ge1$ and let $\Omega\ge0$ bound the energy gaps of neighbouring spins, $|E_{s+1}-E_s|\le\Omega$ whenever $s,s+1\in\mathcal S$ (for instance $\Omega=1$, Corollary C.4). Then for every $z\in\mathbb C$ and every single-site operator $A=\mathbb 1\otimes\dots\otimes a\otimes\dots\otimes\mathbb 1$,
--
--   $$\big\|e^{zH}Ae^{-zH}\big\|\ \le\ 3\,e^{|z|\,\Omega}\,\|A\|$$
--
--   (operator norms).
--
--   Differences from the source:
--   - correction: ‖e^{zH}Ae^{−zH}‖ ≤ 3·e^{|z|Ω} (Eq. (E.19)) → ≤ 3 e^{|z|Ω} ‖A‖; reason: the printed bound is not scale invariant: for A = t·S^Z_1, z = 0 and t > 6 the left side is t/2 > 3; the proof (E.21)–(E.22) carries the factor ‖A‖
--   - reading: Ω the constant of Corollary C.4 → any Ω ≥ 0 with |E_{s+1} − E_s| ≤ Ω for neighbouring spins; reason: this is the property of Ω the proof uses ('the fact |E_{s+δ} − E_s| ≤ Ω'); Ω = 1 satisfies it
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma E.4, p. 52

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Lemma E.4** (p. 52), corrected (the factor `‖A‖`): if `Ω ≥ 0` bounds the energy gaps of
neighbouring spins, `|E_{s+1} − E_s| ≤ Ω`, then for every `z ∈ ℂ` and single-site operator `A`,
`‖e^{zH} A e^{−zH}‖ ≤ 3 e^{|z| Ω} ‖A‖` (operator norms). -/
theorem lemma_E_4 (n : ℕ) (hn : 1 ≤ n) (Ω : ℝ) (hΩ0 : 0 ≤ Ω)
    (hΩ : ∀ s ∈ spins n, s + 1 ∈ spins n → |energy n (s + 1) - energy n s| ≤ Ω)
    (z : ℂ) (i : Fin n) (a : Matrix Bool Bool ℂ) :
    opNorm (NormedSpace.exp (z • Hn n) * siteOp i a * NormedSpace.exp ((-z) • Hn n)) ≤
      3 * Real.exp (‖z‖ * Ω) * opNorm (siteOp i a) := by sorry

end DaviesMFHeis
