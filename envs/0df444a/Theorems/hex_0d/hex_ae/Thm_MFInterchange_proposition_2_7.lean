-- Prove2me | Theorems.hex_0d.hex_ae.Thm_MFInterchange_proposition_2_7
-- name    : MFInterchange.proposition_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:41.078794+00:00
-- url     : https://prove2.me/theorems/0dae10d9-c99a-5344-baf4-541611982db2
-- title:
--   Proposition 2.7 — $\ker\mathcal L_{\rm loc}=\mathbb C I$; the Gibbs state is the unique stationary state of the Schrödinger-picture generator
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For $n\ge2$, $d\ge2$, $\beta>0$ and every Gell-Mann family: (a) $\ker\mathcal L_{\rm loc}=\mathrm{span}_{\mathbb C}\{I\}$; (b) $\rho$ is positive definite (full rank) with $\mathrm{Tr}\rho=1$ and $\mathcal L_{\rm loc}^\dagger(\rho)=0$, where $\mathcal L_{\rm loc}^\dagger$ is the Hilbert–Schmidt adjoint (the Schrödinger-picture generator); (c) every density matrix $\sigma$ (positive semidefinite, trace one) with $\mathcal L_{\rm loc}^\dagger(\sigma)=0$ equals $\rho$.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - generalization: ρ is the unique FULL-RANK stationary state → ρ is the unique stationary density matrix (no full-rank hypothesis on σ); reason: drops a hypothesis; specializes to the source claim by restricting σ to full-rank states
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Proposition 2.7, p. 11

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology
open scoped ComplexOrder

namespace MFInterchange

/-- **Proposition 2.7** (arXiv:2610.01987v2, p. 11). `ker L_loc = ℂ I`; the Gibbs state is a
full-rank stationary state of the Schrödinger-picture generator `L_loc†` and the only stationary
density matrix. -/
theorem proposition_2_7 (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ)
    (hβ : 0 < β) :
    LinearMap.ker (Lloc G β n) = Submodule.span ℂ {(1 : Op d n)} ∧
    (rho d n β).PosDef ∧ Matrix.trace (rho d n β) = 1 ∧
    SysBathGibbs.hsAdjoint (Lloc G β n) (rho d n β) = 0 ∧
    ∀ σ : Op d n, σ.PosSemidef → Matrix.trace σ = 1 →
      SysBathGibbs.hsAdjoint (Lloc G β n) σ = 0 → σ = rho d n β := by sorry

end MFInterchange
