-- Prove2me | Theorems.hex_1b.hex_73.Thm_MFInterchange_lemma_2_9
-- name    : MFInterchange.lemma_2_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:47.687203+00:00
-- url     : https://prove2.me/theorems/1b7320c4-98f9-5f1b-8304-87f84b6827a1
-- title:
--   Lemma 2.9 — the Lie algebra twirl $\mathcal T$ is $SU(d)\times S_n$-equivariant
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$, every Gell-Mann family, $U\in SU(d)$, $\sigma\in S_n$ and $X\in B(\mathcal H)$: $\mathcal T(Q(U)P(\sigma)XP(\sigma)^\dagger Q(U)^\dagger)=Q(U)P(\sigma)\mathcal T(X)P(\sigma)^\dagger Q(U)^\dagger$, where $\mathcal T(X)=\sum_{i=1}^n\sum_{\alpha=0}^{d^2-1}(J^\alpha_i)^\dagger XJ^\alpha_i$ (2.25) with $J^0_i=I/d$.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma 2.9, p. 12

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma 2.9** (arXiv:2610.01987v2, p. 12). The Lie algebra twirl `T` is equivariant under the
joint action of `SU(d) × S_n`. -/
theorem lemma_2_9 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d)
    (U : Matrix.specialUnitaryGroup (Fin d) ℂ) (σ : Equiv.Perm (Fin n)) (X : Op d n) :
    twirl G (conjQP U σ X) = conjQP U σ (twirl G X) := by sorry

end MFInterchange
