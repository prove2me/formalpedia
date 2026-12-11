-- Prove2me | Theorems.hex_44.hex_89.Thm_MFInterchange_lemma_B_3
-- name    : MFInterchange.lemma_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:11.384525+00:00
-- url     : https://prove2.me/theorems/448997ca-e3be-525d-a016-6eb49b645fd7
-- title:
--   Lemma B.3 — $\mathrm{Tr}_i(\Pi_\lambda)=\sum_{\nu\in\lambda^-}\frac{\dim V^\lambda}{\dim V^\nu}\Pi^{\hat\imath}_\nu$ for every site $i$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $d\ge2$, $n=m+1\ge2$, every site $i\in[n]$ and $\lambda\in\Omega_{n,d}$: the partial trace of $\Pi_\lambda$ over tensor factor $i$ equals $\sum_{\nu\in\lambda^-}\frac{\dim V^\lambda}{\dim V^\nu}\Pi^{\hat\imath}_\nu$, where $\lambda^-\subseteq\Omega_{n-1,d}$ is the set of diagrams obtained from $\lambda$ by removing one box and $\Pi^{\hat\imath}_\nu$ is the Schur–Weyl projector of $\Omega_{n-1,d}$ acting on the remaining $n-1$ factors.
--
--   Differences from the source:
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - encoding: H_î = ⊗_{j≠i} C^d → operators on (C^d)^{⊗(n−1)}, the remaining factors in their natural order (Tr_i via Fin.insertNth i); reason: the identification the paper uses in (B.2); no instance changes
--   - encoding: λ⁻ = diagrams obtained from λ by removing a box → ν ∈ Ω_{n−1,d} with ν ⊆ λ (Young diagram inclusion); reason: for |ν| = |λ| − 1 inclusion is exactly removal of one box
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma B.3, p. 21

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma B.3** (arXiv:2610.01987v2, p. 21). For `λ ∈ Ω_{n,d}` (`n = m + 1`) and every site `i`,
`Tr_i(Π_λ) = ∑_{ν ∈ λ⁻} (dim V^λ / dim V^ν) Π^{î}_ν`, with `Π^{î}_ν` the isotypic projector of
`Ω_{n−1,d}` on the remaining `n − 1` factors. -/
theorem lemma_B_3 (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) (i : Fin (m + 1)) (lam : Omega d (m + 1)) :
    ptrace i (Pi lam) = ∑ ν ∈ minusSet lam, ((dimV lam : ℂ) / (dimV ν : ℂ)) • Pi ν := by sorry

end MFInterchange
