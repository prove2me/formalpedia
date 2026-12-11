-- Prove2me | Theorems.hex_27.hex_3c.Thm_DaviesMFHeis_lemma_F_17
-- name    : DaviesMFHeis.lemma_F_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:31.046033+00:00
-- url     : https://prove2.me/theorems/273ce1ce-9d6f-5262-bc90-2cf07d420b02
-- title:
--   Lemma F.17 — tail bounds $\sum_{\ell\ge s}A_\ell\le\frac{4n}{s(2-\beta)}A_s$, $\sum_{\ell\ge s}(\ell-s)A_\ell\le\frac{16n^2}{s^2(2-\beta)^2}A_s$ (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Lemma F.17 (tail bounds on second moments).** Fix $0\le\beta<2$, $n\ge1$, and let $A_s=s^2\pi(s)$. For every spin $s\in\mathcal S$ with $s\ge m:=8\sqrt{n/(2-\beta)}$,
--
--   $$\sum_{\ell\in\mathcal S,\ \ell\ge s}A_\ell\ \le\ \frac{4n}{s(2-\beta)}A_s,\qquad \sum_{\ell\in\mathcal S,\ \ell\ge s}(\ell-s)A_\ell\ \le\ \frac{16n^2}{s^2(2-\beta)^2}A_s .$$
--
--   (The summation index $\ell$ is a spin here.)
--
--   Differences from the source:
--   - reading: β < 2 → 0 ≤ β < 2; reason: the standing range β ≥ 0 of the paper
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Lemma F.17, p. 63

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

open Classical in
/-- **Lemma F.17** (p. 63). Fix `β < 2` and let `A_s = s² π(s)`. For every spin `s ≥ 8√(n/(2−β))`:
`∑_{ℓ ≥ s} A_ℓ ≤ 4n/(s(2−β)) A_s` and `∑_{ℓ ≥ s} (ℓ − s) A_ℓ ≤ 16n²/(s²(2−β)²) A_s` (sums over spins
`ℓ ∈ S`). -/
theorem lemma_F_17 (β : ℝ) (hβ0 : 0 ≤ β) (hβ2 : β < 2) (n : ℕ) (hn : 1 ≤ n) (s : ℝ)
    (hs : s ∈ spins n) (hsm : 8 * Real.sqrt (n / (2 - β)) ≤ s) :
    ∑ l ∈ (spins n).filter (fun l => s ≤ l), l ^ 2 * piS β n l ≤
        4 * n / (s * (2 - β)) * (s ^ 2 * piS β n s) ∧
    ∑ l ∈ (spins n).filter (fun l => s ≤ l), (l - s) * (l ^ 2 * piS β n l) ≤
        16 * n ^ 2 / (s ^ 2 * (2 - β) ^ 2) * (s ^ 2 * piS β n s) := by sorry

end DaviesMFHeis
