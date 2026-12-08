-- Prove2me | Theorems.hex_2e.hex_af.Thm_FermiLeeYang_theorem_7
-- name    : FermiLeeYang.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:31.104968+00:00
-- url     : https://prove2.me/theorems/2eaf57c1-9a34-5a4a-8bd1-baa3423aa223
-- title:
--   Theorem 7 — for small $\epsilon>0$ the interacting Trotterized partition function $\mathcal Z_\epsilon(H,u)$ is zero-free on the open unit polydisc
-- statement:
--   For every fermionic Lee-Yang Hamiltonian $H$ (Definition 1) there is $\epsilon_0>0$ such that for every $\epsilon\in(0,\epsilon_0)$, every number of Trotter layers $M\ge1$ and every $u\in\mathbb C^{N\times M}$ with $|u_{i,m}|<1$ for all $i,m$, the Trotterized partition function $\mathcal Z_\epsilon(H,u)=\mathrm{Tr}\prod_{m}[e^{-\epsilon H_0}(\prod_kT_kT_k^\dagger)\prod_i(I-n_i+u_{i,m}n_i)]$ of Eq. (39), $T_k=I+\epsilon U_kr_ks_k$, is nonzero.
--
--   Differences from the source:
--   - reading: 'for all sufficiently small ϵ > 0' → ∃ ϵ₀ > 0 such that the claim holds for every ϵ ∈ (0, ϵ₀) and every M ≥ 1 (ϵ₀ depends only on H); reason: the proof's threshold comes from Eq. (48), ⟨0|e^{−ϵH₀}Π_k T_kT_k†|0⟩ ≠ 0, which does not involve M; with ϵ = β/M this is the paper's use in Section 3.1
--   - reading: Π_k T_k T_k† → Π_k (T_k T_k†) with k increasing; reason: the paper does not fix the order of the terms; the proof works for any fixed order
--   - encoding: ϵ := β/M → ϵ any positive real, M ≥ 1 any number of layers; reason: 𝒵_ϵ(H, u) depends on ϵ and M only, and every ϵ > 0 equals β/M for β = ϵM
--   - encoding: Π_{m ∈ Z_M} and Π_i → products over layers taken left to right in increasing m; the commuting field factors in increasing i; reason: the paper's ordering of the layers (cyclic under the trace); the n_i commute
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
--   - encoding: r_k, s_k ∈ 𝒬, finitely many terms → QOp N records a sign and an orthonormal pair (v, w) (star v ⬝ᵥ v = 1, star w ⬝ᵥ w = 1, star v ⬝ᵥ w = 0); the terms are indexed by Fin K, K = 0 allowed; reason: same set 𝒬; different terms use unrelated pairs as in the paper
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Theorem 7, p. 12

import Definitions.hex_9a.hex_79.Def_FermiLeeYang_Trotter
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Theorem 7**. For every Hamiltonian of Definition 1 there is `ϵ₀ > 0` such that for every
`ϵ ∈ (0, ϵ₀)` and every number of Trotter layers `M ≥ 1`, the Trotterized partition function
`𝒵_ϵ(H, u)` of Eq. (39) is nonzero on the open unit polydisc `|u_{i,m}| < 1`
(arXiv:2609.23942v2, Theorem 7, p. 12). -/
theorem theorem_7 {N : ℕ} (d : LYHam N) :
    ∃ ϵ₀ : ℝ, 0 < ϵ₀ ∧ ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ → ∀ M : ℕ, 1 ≤ M →
      ∀ u : Fin N → Fin M → ℂ, (∀ i m, ‖u i m‖ < 1) → d.trotter ϵ M u ≠ 0 := by sorry

end FermiLeeYang
