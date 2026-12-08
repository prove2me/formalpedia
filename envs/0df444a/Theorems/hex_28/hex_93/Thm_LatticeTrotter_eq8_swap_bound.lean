-- Prove2me | Theorems.hex_28.hex_93.Thm_LatticeTrotter_eq8_swap_bound
-- name    : LatticeTrotter.eq8_swap_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:18.447374+00:00
-- url     : https://prove2.me/theorems/2893732f-0fcd-5d11-ac8b-e577b1a8b972
-- title:
--   Eq. (8): $\|[e^{-itH_{k,k+1}},e^{-itH_{l,l+1}}]\|\le2t^2$ if $|k-l|=1$, and $0$ otherwise
-- statement:
--   Let $H=\sum_{j=1}^{n-1}H_{j,j+1}$ be a normalized $n$-qubit lattice Hamiltonian and $k,l\in\{1,\dots,n-1\}$. For every real $t$: if $|k-l|=1$ then $\big\|[e^{-itH_{k,k+1}},e^{-itH_{l,l+1}}]\big\|\le2t^2$, and otherwise the commutator $[e^{-itH_{k,k+1}},e^{-itH_{l,l+1}}]$ is $0$.
--
--   Differences from the source:
--   - encoding: n-qubit lattice Hamiltonian H = Σ_{j=1}^{n−1} H_{j,j+1}, each H_{j,j+1} Hermitian, acting nontrivially only on qubits j, j+1, max_j ‖H_{j,j+1}‖ ≤ 1 → LatticeHam n with two-qubit terms h_j (4×4 matrices), H_{j,j+1} = embed n h_j j = I_{2^{j−1}} ⊗ h_j ⊗ I_{2^{n−j−1}} on the basis Fin n → Fin 2 (paper qubit q = coordinate q−1); IsNormalized: h_j Hermitian and ‖h_j‖ ≤ 1 for 1 ≤ j ≤ n−1; reason: an operator acting nontrivially only on qubits j, j+1 is exactly I ⊗ h ⊗ I for a two-qubit h, and ‖I ⊗ h ⊗ I‖ = ‖h‖
--   - reading: "≤ 2t² if |k−l| = 1 and 0 otherwise" → for |k−l| ≠ 1 the commutator itself is 0 (k = l included); t any real; reason: the next sentence: the exponentials may be swapped "without error unless their supports overlap"; a zero commutator has norm 0
--   - generalization: n qubits (the paper's even-odd limits presuppose even n) → every n ∈ ℕ; reason: for even n this is the paper's statement; the swap bound does not depend on the parity of n
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Eq. (8) (swap bound), p. 3

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas
import Definitions.hex_8b.hex_46.Def_LatticeTrotter_Lattice

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Eq. (8) (swap bound; arXiv:1901.00564v2, p. 3). For a normalized lattice Hamiltonian and
bonds `k, l ∈ {1, …, n−1}`: `‖[e^{−itH_{k,k+1}}, e^{−itH_{l,l+1}}]‖ ≤ 2t²` if `|k − l| = 1`,
and the commutator is `0` otherwise. -/
theorem eq8_swap_bound (n : ℕ) (L : LatticeHam n) (hL : L.IsNormalized) (k l : ℕ)
    (hk : k ∈ bonds n) (hl : l ∈ bonds n) (t : ℝ) :
    ((k = l + 1 ∨ l = k + 1) → ‖ad (U (L.term k) t) (U (L.term l) t)‖ ≤ 2 * t ^ 2) ∧
    (¬(k = l + 1 ∨ l = k + 1) → ad (U (L.term k) t) (U (L.term l) t) = 0) := by sorry

end LatticeTrotter
