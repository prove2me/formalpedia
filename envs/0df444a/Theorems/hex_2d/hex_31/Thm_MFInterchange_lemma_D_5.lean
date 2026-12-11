-- Prove2me | Theorems.hex_2d.hex_31.Thm_MFInterchange_lemma_D_5
-- name    : MFInterchange.lemma_D_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:03.20327+00:00
-- url     : https://prove2.me/theorems/2d314f42-7362-566f-a0df-64d587f062f4
-- title:
--   Lemma D.5 — for $n\ge d$ every legal non-zero rate satisfies $e^{-2\beta}/d^2\le L_{\lambda\to\mu}\le n$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $d\ge3$, every Gell-Mann family, $\beta>0$, $n\ge d$ and $\lambda\ne\mu\in\Omega_{n,d}$ with $\lambda\sim\mu$: $\frac{e^{-2\beta}}{d^2}\le L_{\lambda\to\mu}\le n$, where $L_{\lambda\to\mu}=\mathrm{Tr}(\Pi_\lambda\mathcal L_{\rm loc}(\Pi_\mu))/\mathrm{Tr}(\Pi_\lambda)$ is the Young diagram generator (Metropolis weight).
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - encoding: L ∈ R^{|Ω_{n,d}|×|Ω_{n,d}|} and gap(L) the smallest non-zero eigenvalue of −L → L as a complex matrix with entries Tr(Π_λ L_loc(Π_μ))/Tr(Π_λ) (3.19) (real by Corollary 3.4); gap(L) = DaviesMFHeis.matGap; reason: Lean convention; same matrix and spectrum
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma D.5, p. 33

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma D.5** (arXiv:2610.01987v2, p. 33). For `n ≥ d`, every legal non-zero transition rate
satisfies `a_{β,d} := e^{−2β}/d² ≤ L_{λ→μ} ≤ n`. -/
theorem lemma_D_5 (d : ℕ) (hd : 3 ≤ d) (G : GellMann d) (β : ℝ) (hβ : 0 < β) (n : ℕ)
    (hn : d ≤ n) (lam μ : Omega d n) (hne : lam ≠ μ) (hadj : Adj lam μ) :
    Real.exp (-2 * β) / (d : ℝ) ^ 2 ≤ (chain G β n lam μ).re ∧ (chain G β n lam μ).re ≤ n := by sorry

end MFInterchange
