-- Prove2me | Theorems.hex_44.hex_f0.Thm_LatticeTrotter_ordering_robustness
-- name    : LatticeTrotter.ordering_robustness
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:22.332484+00:00
-- url     : https://prove2.me/theorems/44f0d34d-2a8f-58d4-b6ec-86fc44cb87fd
-- title:
--   Ordering robustness: $\|\prod_je^{-itH_{\sigma(j),\sigma(j)+1}}-e^{-itH}\|=O(nt^2)$ for every ordering $\sigma$, with reordering cost $\le4nt^2$
-- statement:
--   Let $H=\sum_{j=1}^{n-1}H_{j,j+1}$ be a normalized $n$-qubit lattice Hamiltonian, $\sigma$ a permutation of $\{1,\dots,n-1\}$ and $V_\sigma(t)=\prod_{j=1}^{n-1}e^{-itH_{\sigma(j),\sigma(j)+1}}$ (the factor $j=1$ leftmost). Then
--   (a) for every $t\ge0$, $\big\|V_\sigma(t)-e^{-itH_{\mathrm{even}}}e^{-itH_{\mathrm{odd}}}\big\|\le4nt^2$;
--   (b) there is a constant $C$ such that $\big\|V_\sigma(t)-e^{-itH}\big\|\le Cnt^2$ for every $n$, every normalized lattice Hamiltonian, every $\sigma$ and every $t\ge0$, i.e. the first-order formula has error $O(nt^2)$ for every ordering of the terms.
--
--   Differences from the source:
--   - encoding: n-qubit lattice Hamiltonian H = Σ_{j=1}^{n−1} H_{j,j+1}, each H_{j,j+1} Hermitian, acting nontrivially only on qubits j, j+1, max_j ‖H_{j,j+1}‖ ≤ 1 → LatticeHam n with two-qubit terms h_j (4×4 matrices), H_{j,j+1} = embed n h_j j = I_{2^{j−1}} ⊗ h_j ⊗ I_{2^{n−j−1}} on the basis Fin n → Fin 2 (paper qubit q = coordinate q−1); IsNormalized: h_j Hermitian and ‖h_j‖ ≤ 1 for 1 ≤ j ≤ n−1; reason: an operator acting nontrivially only on qubits j, j+1 is exactly I ⊗ h ⊗ I for a two-qubit h, and ‖I ⊗ h ⊗ I‖ = ‖h‖
--   - generalization: H_odd = Σ_{k=1}^{n/2} H_{2k−1,2k}, H_even = Σ_{k=1}^{n/2−1} H_{2k,2k+1} (limits presuppose even n) → H_odd = Σ_{j odd, 1 ≤ j ≤ n−1} H_{j,j+1}, H_even = Σ_{j even, 1 ≤ j ≤ n−1} H_{j,j+1}, for every n ∈ ℕ (n ≤ 1: no bonds, H = 0); reason: for even n the sums are the paper's; odd n (and the trivial n ≤ 1) are added cases, so the statement specializes to the source
--   - reading: ∏_{j=1}^{n−1} e^{−itH_{σ(j),σ(j)+1}} (product order not specified); error "upper bounded by" (9), "incurring error 4nt² = O(nt²)" (p. 4), "the same asymptotic error bound for an arbitrary ordering" → product with the factor j = 1 leftmost; σ : Equiv.Perm (Fin (n−1)), bond σ(j) = (σ j) + 1; clause (a) the explicit 4nt² reordering bound, clause (b) ∃ C uniform in n, H, σ and t ≥ 0; reason: the claim is for every σ, and reversing the product order is composing σ with the reversal permutation, so either convention gives the same family of statements; the O(nt²) of the letter is uniform in n
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Ordering robustness (first-order formula, any ordering), pp. 3-4

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas
import Definitions.hex_8b.hex_46.Def_LatticeTrotter_Lattice

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Ordering robustness (arXiv:1901.00564v2, pp. 3-4). For a normalized `n`-qubit lattice
Hamiltonian and any permutation `σ` of the bonds `{1, …, n−1}`, let
`V_σ(t) = Π_{j=1}^{n−1} e^{−itH_{σ(j),σ(j)+1}}` (the factor `j = 1` leftmost). Then
(a) `‖V_σ(t) − e^{−itH_even}e^{−itH_odd}‖ ≤ 4nt²` for `t ≥ 0`, and
(b) `‖V_σ(t) − e^{−itH}‖ = O(nt²)`: one constant `C` for all `n`, `H`, `σ` and `t ≥ 0`.
(Bond `j ∈ {1, …, n−1}` is `Fin (n−1)` element `j − 1`.) -/
theorem ordering_robustness :
    (∀ (n : ℕ) (L : LatticeHam n), L.IsNormalized → ∀ σ : Equiv.Perm (Fin (n - 1)),
      ∀ t : ℝ, 0 ≤ t →
        ‖(List.ofFn fun j : Fin (n - 1) => U (L.term ((σ j : ℕ) + 1)) t).prod -
            S1 L.Hodd L.Heven t‖ ≤ 4 * (n : ℝ) * t ^ 2) ∧
    (∃ C : ℝ, ∀ (n : ℕ) (L : LatticeHam n), L.IsNormalized →
      ∀ σ : Equiv.Perm (Fin (n - 1)), ∀ t : ℝ, 0 ≤ t →
        ‖(List.ofFn fun j : Fin (n - 1) => U (L.term ((σ j : ℕ) + 1)) t).prod - U L.H t‖ ≤
          C * (n : ℝ) * t ^ 2) := by sorry

end LatticeTrotter
