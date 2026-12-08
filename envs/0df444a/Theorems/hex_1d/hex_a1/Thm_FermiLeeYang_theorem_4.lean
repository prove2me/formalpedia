-- Prove2me | Theorems.hex_1d.hex_a1.Thm_FermiLeeYang_theorem_4
-- name    : FermiLeeYang.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:30.348568+00:00
-- url     : https://prove2.me/theorems/1da10204-4a75-5b69-8d49-03ffd6bdc6c9
-- title:
--   Theorem 4 — the free-fermion Trotterized partition function $\mathcal Z_\epsilon(H_0,u)$ is zero-free on the open unit polydisc
-- statement:
--   Let $H_0$ be the free-fermion Hamiltonian (2b) with positive-semidefinite hopping matrix $A$ and antisymmetric pairing matrix $B$ on $N$ modes. For every $\epsilon>0$, every $M\ge1$ and every $u\in\mathbb C^{N\times M}$ with $|u_{i,m}|<1$ for all $i,m$, $\mathcal Z_\epsilon(H_0,u)=\mathrm{Tr}\prod_{m=0}^{M-1}[e^{-\epsilon H_0}\prod_i(I-n_i+u_{i,m}n_i)]\ne0$.
--
--   Differences from the source:
--   - reading: 'any free-fermion Hamiltonian H₀ defined in Eq. (2)' → A positive semidefinite and Bᵀ = −B; reason: Section 2 (p. 9) states the standing hypothesis 'free-fermion Hamiltonians H₀ with A ⪰ 0'; without it the claim fails (N = M = 1, A = a < 0: 𝒵 = 1 + e^{−ϵa}u vanishes at |u| = e^{ϵa} < 1)
--   - encoding: ϵ := β/M → ϵ any positive real, M ≥ 1; reason: 𝒵_ϵ(H₀, u) depends on ϵ and M only, and every ϵ > 0 equals β/M for β = ϵM
--   - encoding: Π_{m ∈ Z_M} and Π_{i ∈ Z_N} → products over layers left to right in increasing m; field factors in increasing i; reason: the paper's order; the n_i commute
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Theorem 4, p. 10

import Definitions.hex_9a.hex_79.Def_FermiLeeYang_Trotter
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Theorem 4**. For every free-fermion Hamiltonian `H₀` of Eq. (2b) with positive-semidefinite `A`
and antisymmetric `B`, every `ϵ > 0` and every `M ≥ 1`, the Trotterized partition function
`𝒵_ϵ(H₀, u)` of Eq. (26) is nonzero on the open unit polydisc `|u_{i,m}| < 1`
(arXiv:2609.23942v2, Theorem 4, p. 10). -/
theorem theorem_4 {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (hA : A.PosSemidef) (hB : Bᵀ = -B)
    (ϵ : ℝ) (hϵ : 0 < ϵ) (M : ℕ) (hM : 1 ≤ M) (u : Fin N → Fin M → ℂ)
    (hu : ∀ i m, ‖u i m‖ < 1) :
    trotterFree A B ϵ M u ≠ 0 := by sorry

end FermiLeeYang
