-- Prove2me | Theorems.hex_06.hex_05.Thm_SFHeisGap_theorem_1
-- name    : SFHeisGap.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:35.469171+00:00
-- url     : https://prove2.me/theorems/06054367-b021-5559-bcce-662c6db57fd7
-- title:
--   Theorem 1 — $E_2-E_1\ge2\min_i\mu^z_i$ for every Suzuki-Fisher Hamiltonian; non-degenerate ground state when all $\mu^z_i>0$
-- statement:
--   Let $E_1\le E_2\le\cdots\le E_{2^n}$ be the eigenvalues, counted with multiplicity, of a Suzuki-Fisher Hamiltonian $H$ on $n\ge1$ qubits (Definition 1: an arbitrary graph, real couplings with $\big\|\begin{pmatrix}J^{xx}&J^{xy}\\J^{yx}&J^{yy}\end{pmatrix}\big\|\le J^z$ on every edge, $\mu^z_i\ge0$, arbitrary transverse fields $\mu^x,\mu^y$). Then $E_2-E_1\ge2\mu$ (4), where $\mu=\min_{i\in V}\mu^z_i$ is the smallest Z-field. In particular, if all Z-fields $\mu^z_i$ are positive then the ground state of $H$ is non-degenerate (the $E_1$-eigenspace is one-dimensional) and separated from excited states by an energy gap of at least $2\mu$.
--
--   Differences from the source:
--   - reading: the norm in Eq. (3) is not named → the operator (spectral) norm of the real 2×2 coupling matrix (the ℓ² operator norm, largest singular value); reason: the paper says (3) becomes J^z ≥ max{|J^xx|,|J^yy|} when J^xy = J^yx = 0, which excludes the Frobenius norm; the Comment on p. 4 reduces each edge to J^xy = J^yx = 0 by Z-rotations, under which the reduced diagonal entries are ± the singular values, so (3) must bound the largest singular value
--   - encoding: a graph G = (V, E) with n vertices, the sum over (i,j) ∈ E → a SimpleGraph on Fin n, each edge listed once as (i,j) with i < j and couplings J•(i,j); reason: with both J^xy and J^yx free the orientation loses no generality; same Hamiltonians
--   - encoding: E_1 ≤ E_2 ≤ ⋯ ≤ E_{2^n}, the eigenvalues of H → eigE H k: the k-th entry of the roots of the characteristic polynomial (with multiplicity, real parts) sorted increasingly; reason: H is Hermitian, so its characteristic roots are real and counted with multiplicity; same values
--   - encoding: non-degenerate eigenvalue → the eigenspace {v : A v = λ v} has finrank 1 over ℂ; reason: the definition of non-degenerate
--   - encoding: n qubits, µ = min_{i∈V} µ^z_i → 1 ≤ n and µ = ⨅ i : Fin n, µ^z_i; reason: the minimum over V and E_2 require n ≥ 1; on the nonempty finite index set the infimum is the minimum
-- source:
--   Bravyi, Gosset, Liu and Wong, Efficient quantum algorithm for Heisenberg spin systems, arXiv:2607.14401v1, Theorem 1, p. 2

import Mathlib
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace SFHeisGap

/-- **Theorem 1** (arXiv:2607.14401v1, Theorem 1, p. 2). Let `E_1 ≤ E_2 ≤ ⋯ ≤ E_{2^n}` be the
eigenvalues (counted with multiplicity) of a Suzuki-Fisher Hamiltonian `H` on `n ≥ 1` qubits
(Definition 1: an arbitrary graph, couplings with `‖[[J^{xx}, J^{xy}], [J^{yx}, J^{yy}]]‖ ≤ J^z` in
the spectral norm on every edge, `µ^z_i ≥ 0`, arbitrary transverse fields). Then
`E_2 − E_1 ≥ 2µ` (4), where `µ = min_{i ∈ V} µ^z_i` is the smallest Z-field. In particular, if all
Z-fields are positive, the ground state of `H` is non-degenerate (the `E_1`-eigenspace is
one-dimensional). -/
theorem theorem_1 {n : ℕ} (hn : 1 ≤ n) (D : HeisData n) (hD : D.IsSF) :
    2 * (⨅ i : Fin n, D.μz i) ≤ eigE D.ham 2 - eigE D.ham 1 ∧
      ((∀ i, 0 < D.μz i) → Module.finrank ℂ (eigSpace D.ham (eigE D.ham 1)) = 1) := by sorry

end SFHeisGap
