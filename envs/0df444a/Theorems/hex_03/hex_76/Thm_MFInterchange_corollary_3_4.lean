-- Prove2me | Theorems.hex_03.hex_76.Thm_MFInterchange_corollary_3_4
-- name    : MFInterchange.corollary_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:40.167376+00:00
-- url     : https://prove2.me/theorems/0376ac65-82e9-5cb8-94af-48da4dbfcbe6
-- title:
--   Corollary 3.4 — $\mathcal L_{\rm loc}|_{\mathcal A_d}$ is the generator of a reversible continuous-time Markov chain on $\Omega_{n,d}$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$, $\beta>0$, every Gell-Mann family, with $L_{\lambda\to\mu}=\mathrm{Tr}(\Pi_\lambda\mathcal L_{\rm loc}(\Pi_\mu))/\mathrm{Tr}(\Pi_\lambda)$ (3.19) and $\pi(\lambda)=\mathrm{Tr}(\rho\Pi_\lambda)$: (a) $\mathcal L_{\rm loc}(\Pi_\mu)=\sum_\lambda L_{\lambda\to\mu}\Pi_\lambda$ for every $\mu$; (b) every $L_{\lambda\to\mu}$ is real; (c) $L_{\lambda\to\mu}\ge0$ for $\lambda\ne\mu$; (d) $\sum_\mu L_{\lambda\to\mu}=0$ for every $\lambda$; (e) $\pi(\lambda)>0$ and $\sum_\lambda\pi(\lambda)=1$; (f) $\pi(\lambda)L_{\lambda\to\mu}=\pi(\mu)L_{\mu\to\lambda}$ (detailed balance).
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - reading: "L_loc restricted to A_d gives rise to a classical reversible Markov chain on Ω_{n,d}" → clauses (a)–(f): L_loc|A_d is the matrix L in the basis {Π_λ}, L is a Markov generator (real, non-negative off-diagonal, zero row sums) reversible w.r.t. the probability vector π(λ) = Tr(ρΠ_λ); reason: the paper's phrase spelled out with the rates (3.19) and the stationary measure (C.3)
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Corollary 3.4, p. 15

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Corollary 3.4** (arXiv:2610.01987v2, p. 15). `L_loc` restricted to `A_d = span{Π_λ}` is the
generator of a reversible continuous-time Markov chain on `Ω_{n,d}`: `L_loc(Π_μ) = ∑_λ L_{λ→μ} Π_λ`
with real rates `L_{λ→μ} = Tr(Π_λ L_loc(Π_μ))/Tr(Π_λ)`, nonnegative off the diagonal, zero row sums,
and detailed balance for the probability vector `π(λ) = Tr(ρ Π_λ) > 0`. -/
theorem corollary_3_4 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ)
    (hβ : 0 < β) :
    (∀ μ : Omega d n, Lloc G β n (Pi μ) = ∑ lam : Omega d n, chain G β n lam μ • Pi lam) ∧
    (∀ lam μ : Omega d n, (chain G β n lam μ).im = 0) ∧
    (∀ lam μ : Omega d n, lam ≠ μ → 0 ≤ (chain G β n lam μ).re) ∧
    (∀ lam : Omega d n, ∑ μ : Omega d n, chain G β n lam μ = 0) ∧
    (∀ lam : Omega d n, 0 < piβ β lam) ∧ ∑ lam : Omega d n, piβ β lam = 1 ∧
    ∀ lam μ : Omega d n,
      piβ β lam * (chain G β n lam μ).re = piβ β μ * (chain G β n μ lam).re := by sorry

end MFInterchange
