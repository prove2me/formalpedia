-- Prove2me | Theorems.hex_11.hex_56.Thm_DaviesMFHeis_observation_3_2
-- name    : DaviesMFHeis.observation_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:09.469658+00:00
-- url     : https://prove2.me/theorems/115644be-869e-5714-9386-df05ba9d1ae0
-- title:
--   Observation 3.2 — $\mathrm{comm}(S_n)$ and its KMS complement are $\mathcal L_{\rm loc}$-invariant; the gap is the minimum over the two (corrected: $H=-S^2_{\rm tot}/n$)
-- statement:
--   Throughout, $n\ge 1$ qubits carry the spin-$\tfrac12$ operators $S^\alpha_i=\sigma^\alpha_i/2$ ($\alpha\in\{X,Y,Z\}$), $S^\alpha_{\rm tot}=\sum_i S^\alpha_i$ and $S^2_{\rm tot}=\sum_\alpha (S^\alpha_{\rm tot})^2$. The Hamiltonian is $H=-\frac1n S^2_{\rm tot}$, with energy $E_s=-s(s+1)/n$ on the spin-$s$ projection $\Pi_s$ (the eigenprojection of $S^2_{\rm tot}$ for $s(s+1)$), $s\in\mathcal S=\{n/2-k:\ k\in\mathbb N,\ 2k\le n\}$. The Gibbs state is $\rho=e^{-\beta H}/Z_\beta$, the KMS inner product is $\langle X,Y\rangle_\rho=\mathrm{Tr}[\rho^{1/2}X^\dagger\rho^{1/2}Y]$, and $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5) of $H$ with the $3n$ single-site jumps $S^\alpha_i$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$.
--
--   **Observation 3.2.** For $\beta\ge0$ and $n\ge1$, both $\mathrm{comm}(S_n)$ and its KMS orthogonal complement $\mathrm{comm}(S_n)^{\perp_\rho}$ are invariant under $\mathcal L_{\rm loc}$, and
--
--   $$\mathrm{gap}(\mathcal L_{\rm loc})=\min\Big\{\mathrm{gap}\big(\mathcal L_{\rm loc}|_{\mathrm{comm}(S_n)}\big),\ \min\mathrm{spec}\big(-\mathcal L_{\rm loc}|_{\mathrm{comm}(S_n)^{\perp_\rho}}\big)\Big\},$$
--
--   where the gap of a restriction is the smallest nonzero eigenvalue of $-\mathcal L_{\rm loc}$ on the subspace and $\min\mathrm{spec}$ its smallest eigenvalue.
--
--   This is the first step of the decomposition of $\mathcal B(\mathcal H)$ used for the lower bound.
--
--   Differences from the source:
--   - correction: H = −(1/n) Σ_{i<j} S_i·S_j (Eq. (1.1), p. 2) → H = −(1/n) S²_tot = 2·H_(1.1) − 3/4, energies −s(s+1)/n (MFHeisGibbs.Hn); reason: every computation of the paper uses the energies −s(s+1)/n: Remark 2.4 (p. 7), ρΠ_s = Z⁻¹e^{(β/n)s(s+1)}Π_s (p. 14), Z_β and π(s) in (D.8) (p. 38); by (A.16)–(A.17) (p. 29) these are the energies of 2H_(1.1) − 3/4; the shift changes neither ρ nor any Bohr frequency, while (1.1) taken literally halves every energy gap and moves the critical point from β = 2 to β = 4
--   - encoding: min spec of a restriction (undefined on the zero space, which occurs for n = 1) → EReal infimum of the eigenvalues of the restriction, ⊤ on the zero subspace; reason: for n = 1, comm(S_1) is everything and the formula then reads gap = min(gap, ⊤)
--   - encoding: gap = smallest nonzero eigenvalue of −L (p. 6) → gap valued in EReal: the infimum of −Re μ over the nonzero eigenvalues μ of L (⊤ if there is none); reason: the eigenvalues of the KMS self-adjoint generators are real, so −Re μ is the eigenvalue of −L; EReal only fixes the value on an empty set
-- source:
--   Basso, Bergamaschi, Lin, Ragone, Stubbs, Spectral Gap of the Davies Generator for the Mean-Field Heisenberg Model, arXiv:2607.21798v1, Observation 3.2, p. 11

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model

open Matrix MFHeisGibbs Set

namespace DaviesMFHeis

/-- **Observation 3.2** (p. 11). `comm(S_n)` and `comm(S_n)^{⊥ρ}` are invariant under `L_loc`, and
`gap(L_loc) = min{gap(L_loc|_{comm(S_n)}), min spec(−L_loc|_{comm(S_n)^{⊥ρ}})}`. -/
theorem observation_3_2 (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) :
    (∀ X ∈ commSn n, Lloc β n X ∈ commSn n) ∧
    (∀ X ∈ kmsPerp β (commSn n), Lloc β n X ∈ kmsPerp β (commSn n)) ∧
    gap (Lloc β n) =
      min (gapOn (Lloc β n) (commSn n)) (minSpecOn (Lloc β n) (kmsPerp β (commSn n))) := by sorry

end DaviesMFHeis
