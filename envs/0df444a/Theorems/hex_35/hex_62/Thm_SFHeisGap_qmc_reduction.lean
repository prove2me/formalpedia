-- Prove2me | Theorems.hex_35.hex_62.Thm_SFHeisGap_qmc_reduction
-- name    : SFHeisGap.qmc_reduction
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:35.324072+00:00
-- url     : https://prove2.me/theorems/35623a1a-c88d-5f47-8fac-68dc12724178
-- title:
--   Quantum MaxCut reduction — on a bipartite graph $Y_AH_{QMC}Y_A$ is Suzuki-Fisher up to an energy shift and isospectral to $H_{QMC}$
-- statement:
--   Let $G$ be a graph on $V=\{0,\dots,n-1\}$ with $V=A\sqcup B$ such that every edge connects $A$ and $B$, let $J_{ij}>0$ be edge weights, $H_{QMC}=-\sum_{(i,j)\in E}J_{ij}|\Psi^-\rangle\langle\Psi^-|_{i,j}$ with the singlet $|\Psi^-\rangle=(|01\rangle-|10\rangle)/\sqrt2$, $Y_A=\prod_{i\in A}Y_i$ and $H=Y_AH_{QMC}Y_A$. Then $H$ is a Suzuki-Fisher Hamiltonian up to an overall energy shift ($H+c\,I\in\mathsf{SF}(n)$ for some real $c$), and the eigenvalues of $H$ coincide with those of $H_{QMC}$, with multiplicity.
--
--   Differences from the source:
--   - reading: the norm in Eq. (3) is not named → the operator (spectral) norm of the real 2×2 coupling matrix (the ℓ² operator norm, largest singular value); reason: the paper says (3) becomes J^z ≥ max{|J^xx|,|J^yy|} when J^xy = J^yx = 0, which excludes the Frobenius norm; the Comment on p. 4 reduces each edge to J^xy = J^yx = 0 by Z-rotations, under which the reduced diagonal entries are ± the singular values, so (3) must bound the largest singular value
--   - encoding: V = AB with every edge connecting A and B → a Finset A of vertices (B its complement) with G.Adj i j → (i ∈ A ↔ j ∉ A); reason: same bipartitions
--   - encoding: eigenvalues of H coincide with those of H_QMC → equal sorted lists of characteristic roots (eigAsc); reason: eigenvalues with multiplicity, both operators Hermitian
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Quantum MaxCut reduction (before Corollary 2), p. 3

import Mathlib
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian
import Definitions.hex_f5.hex_51.Def_SFHeisGap_QMC

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Quantum MaxCut reduction** (arXiv:2607.14401v1, p. 3, before Corollary 2). Let `G` be a graph
on `V = Fin n` with a bipartition `V = A ⊔ B` such that every edge connects `A` and `B`, let
`J_{ij} > 0` be edge weights, `H_QMC = −∑_{(i,j) ∈ E} J_{ij}|Ψ⁻⟩⟨Ψ⁻|_{i,j}` with
`|Ψ⁻⟩ = (|01⟩ − |10⟩)/√2`, `Y_A = ∏_{i ∈ A} Y_i` and `H = Y_A H_QMC Y_A`. Then `H` is a
Suzuki-Fisher Hamiltonian up to an overall energy shift (`H + c·I ∈ SF(n)` for some real `c`),
and the eigenvalues of `H` coincide with those of `H_QMC` (with multiplicity). -/
theorem qmc_reduction {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hbip : ∀ i j, G.Adj i j → (i ∈ A ↔ j ∉ A)) (J : Fin n → Fin n → ℝ)
    (hJ : ∀ i j, i < j → G.Adj i j → 0 < J i j) :
    (∃ c : ℝ, IsSFHam (yOn A * hQMC G J * yOn A + (c : ℂ) • (1 : QOp n))) ∧
      eigAsc (yOn A * hQMC G J * yOn A) = eigAsc (hQMC G J) := by sorry

end SFHeisGap
