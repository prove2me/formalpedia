-- Prove2me | Theorems.hex_31.hex_1b.Thm_ProductStateApprox_swap_example
-- name    : ProductStateApprox.swap_example
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:46.578985+00:00
-- url     : https://prove2.me/theorems/311b0000-b8ca-53f8-a4b6-a9b531ee9f46
-- title:
--   Section 2.1.4 (swap Hamiltonian) — antisymmetric ground state with $e_0=-1$; $\operatorname{tr}[\phi H]\ge0$ for product states
-- statement:
--   Let $d=n\ge2$, $F_{i,j}$ the swap of the qudits $i,j$ and $H=\mathbb E_{i\ne j}F_{i,j}$. Then the antisymmetric state $|\psi\rangle=\frac1{\sqrt{n!}}\sum_{\pi\in S_n}\operatorname{sgn}(\pi)|\pi(1)\rangle\otimes\dots\otimes|\pi(n)\rangle$ is a unit vector with $H|\psi\rangle=-|\psi\rangle$ and $\operatorname{tr}[\psi H]=-1$; $e_0(H)=-1$; every unit vector of energy $-1$ is a multiple of $|\psi\rangle$ (so $\psi$ is *the* ground state); and $\operatorname{tr}[\phi H]\ge0$ for every product state $\phi=\phi_1\otimes\dots\otimes\phi_n$.
--
--   Differences from the source:
--   - reading: 'its ground state is the antisymmetric state' → ψ is a unit eigenvector with eigenvalue −1, e0(H) = −1, and every unit vector of energy −1 is a scalar multiple of ψ; reason: the ground space is spanned by ψ (Λ^n(ℂ^n) is one-dimensional)
--   - generalization: 'tr[ϕH] ≥ 0 for all product states ϕ' → for every product of (possibly mixed) single-qudit states ϕ_1 ⊗ ⋯ ⊗ ϕ_n; reason: pure product states are the case of rank-one ϕ_i
--   - reading: E_{i≠j} with d = n → n ≥ 2 and H = (1/(n(n−1))) Σ_{i≠j} F_{i,j}; reason: E_{i≠j} averages over ordered pairs of distinct sites, which needs n ≥ 2
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Section 2.1.4 (swap Hamiltonian example), p. 12

import Mathlib
import Definitions.hex_10.hex_c3.Def_ProductStateApprox_Hamiltonian

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Section 2.1.4, p. 12 (the swap Hamiltonian): for `n ≥ 2` qudits of dimension `d = n` and
`H = E_{i≠j} F_{i,j}`, the antisymmetric state `|ψ⟩ = (1/√n!) Σ_π sgn(π) |π(1)⟩ ⊗ ⋯ ⊗ |π(n)⟩` is a
ground state with `tr[ψH] = −1` (indeed `H|ψ⟩ = −|ψ⟩`), `e0(H) = −1`, every unit vector of energy
`−1` is a multiple of `|ψ⟩`, and `tr[ϕH] ≥ 0` for every product state `ϕ = ϕ_1 ⊗ ⋯ ⊗ ϕ_n`. -/
theorem swap_example (n : ℕ) (hn : 2 ≤ n) :
    (IsUnitVec (antisymVec n) ∧ swapHamiltonian n *ᵥ antisymVec n = -antisymVec n ∧
        energy (swapHamiltonian n) (antisymVec n) = -1) ∧
      groundEnergy (swapHamiltonian n) = -1 ∧
      (∀ v : (Fin n → Fin n) → ℂ, IsUnitVec v → energy (swapHamiltonian n) v = -1 →
        ∃ c : ℂ, v = c • antisymVec n) ∧
      (∀ ϕ : Fin n → Matrix (Fin n) (Fin n) ℂ, (∀ i, IsState (ϕ i)) →
        0 ≤ (piTensor (Q := fun _ : Fin n => Fin n) ϕ * swapHamiltonian n).trace.re) := by sorry

end ProductStateApprox
