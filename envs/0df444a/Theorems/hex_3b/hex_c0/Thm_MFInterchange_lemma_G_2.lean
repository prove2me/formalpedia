-- Prove2me | Theorems.hex_3b.hex_c0.Thm_MFInterchange_lemma_G_2
-- name    : MFInterchange.lemma_G_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:42.14548+00:00
-- url     : https://prove2.me/theorems/3bc023d2-2e0b-57d4-95f7-6f5a4e4af033
-- title:
--   Lemma G.2 — $\ker\mathcal L_{S_n}=\mathrm{comm}(S_n)$ and the gap of $-\mathcal L_{S_n}$ is exactly $2$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $d\ge2$, $n\ge2$, $\beta>0$, with $\mathcal L_{S_n}(O)=\frac2n\sum_{1\le u<v\le n}(T_{uv}OT_{uv}-O)$ (G.2): (a) $\ker\mathcal L_{S_n}=\mathrm{comm}(S_n)$; (b) the smallest non-zero eigenvalue of $-\mathcal L_{S_n}$ is exactly $2$; (c) $\mathrm{Re}\langle O,-\mathcal L_{S_n}(O)\rangle_\rho\ge2\|O\|_\rho^2$ for every $O\in\mathrm{comm}(S_n)^{\perp\rho}$.
--
--   Differences from the source:
--   - encoding: gap / λ_min real numbers → EReal-valued gap/gapOn/minSpecOn (published DaviesMFHeis), an eigenvalue μ of L read as −Re μ, infimum of an empty set = ⊤; reason: Lean convention; the generators are KMS self-adjoint with real spectrum and the sets are non-empty for n ≥ 2
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma G.2, p. 44

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma G.2** (arXiv:2610.01987v2, p. 44). For `d ≥ 2`, `n ≥ 2`: `ker L_{S_n} = comm(S_n)`, the
spectral gap of `−L_{S_n}` is exactly `2`, and `⟨O, −L_{S_n}(O)⟩_ρ ≥ 2 ‖O‖²_ρ` on `comm(S_n)^{⊥ρ}`. -/
theorem lemma_G_2 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (hβ : 0 < β) :
    LinearMap.ker (LSn d n) = commSn d n ∧
    DaviesMFHeis.gap (LSn d n) = 2 ∧
    ∀ O ∈ SnPerp d n β, 2 * kmsN β O ^ 2 ≤ (kms β O (-(LSn d n O))).re := by sorry

end MFInterchange
