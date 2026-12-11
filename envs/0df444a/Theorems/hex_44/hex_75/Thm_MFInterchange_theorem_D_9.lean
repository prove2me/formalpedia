-- Prove2me | Theorems.hex_44.hex_75.Thm_MFInterchange_theorem_D_9
-- name    : MFInterchange.theorem_D_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:25.899546+00:00
-- url     : https://prove2.me/theorems/447520c0-f574-5bd5-b0a4-ccbccf1e8e36
-- title:
--   Theorem D.9 — one-well regimes: $\mathrm{gap}(L)=\mathrm{gap}(\mathcal L_{\rm loc}|_{\mathcal A_d})\ge n^{-cd^2}$, $c$ universal
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   There is a universal $c>0$ such that for every $d\ge3$ and every $\beta>0$ with $\beta<\beta_{\min}(d)$ or $\beta>d$ there is $N$ such that for every Gell-Mann family and every $n\ge N$: $\mathrm{gap}(L)=\mathrm{gap}(\mathcal L_{\rm loc}|_{\mathcal A_d})$ and $\mathrm{gap}(L)\ge n^{-cd^2}$, $L$ the Young diagram generator of $\mathcal L_{\rm loc}$ (Metropolis weight).
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - encoding: Π_λ the orthogonal projector onto V^λ ⊗ W^λ; dim V^λ, dim W^λ → Π_λ = QAlgorithms.Schur.isotypicProjector λ (the λ-isotypic central idempotent of the S_n tensor action), dim W^λ = finrank of the published Specht module, dim V^λ = finrank of the published Schur module (image of the Young symmetrizer); reason: by Schur–Weyl duality (Theorem 2.1) these are the paper's objects; no instance changes
--   - encoding: L ∈ R^{|Ω_{n,d}|×|Ω_{n,d}|} and gap(L) the smallest non-zero eigenvalue of −L → L as a complex matrix with entries Tr(Π_λ L_loc(Π_μ))/Tr(Π_λ) (3.19) (real by Corollary 3.4); gap(L) = DaviesMFHeis.matGap; reason: Lean convention; same matrix and spectrum
--   - encoding: gap / λ_min real numbers → EReal-valued gap/gapOn/minSpecOn (published DaviesMFHeis), an eigenvalue μ of L read as −Re μ, infimum of an empty set = ⊤; reason: Lean convention; the generators are KMS self-adjoint with real spectrum and the sets are non-empty for n ≥ 2
--   - encoding: β_min(d) = min_{r>1} β_d(r) → βmin d = sInf {β_d(r) : r > 1}; reason: the minimum is attained for d ≥ 3 (Section C.2), so infimum = minimum
--   - reading: "a universal constant c > 0", "for all sufficiently large n, with the threshold depending on β, d" → ∃ c before d and β; ∃ N after d and β, before the Gell-Mann family and n; reason: the quantifier order the sentence states
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Theorem D.9, p. 38

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Theorem D.9** (arXiv:2610.01987v2, p. 38). There is a universal `c > 0` such that whenever
`0 < β < β_min(d)` or `β > d`, `gap(L) = gap(L_loc|A_d) ≥ n^{−c d²}` for all sufficiently large `n`
(threshold depending on `β, d`). -/
theorem theorem_D_9 :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β →
      (β < βmin d ∨ (d : ℝ) < β) → ∃ N : ℕ, ∀ (G : GellMann d) (n : ℕ), N ≤ n →
        DaviesMFHeis.matGap (chain G β n) = DaviesMFHeis.gapOn (Lloc G β n) (Ad d n) ∧
        (((n : ℝ) ^ (-(c * (d : ℝ) ^ 2)) : ℝ) : EReal) ≤ DaviesMFHeis.matGap (chain G β n) := by sorry

end MFInterchange
