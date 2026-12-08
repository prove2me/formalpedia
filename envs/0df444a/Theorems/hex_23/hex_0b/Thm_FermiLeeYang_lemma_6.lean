-- Prove2me | Theorems.hex_23.hex_0b.Thm_FermiLeeYang_lemma_6
-- name    : FermiLeeYang.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:02.187847+00:00
-- url     : https://prove2.me/theorems/230b2774-511e-54a3-a5f0-61a29aa40f75
-- title:
--   Lemma 6 — the auxiliary polynomial $\tilde{\mathcal Z}_\epsilon(u,y,z)$ is nonzero on the open unit polydisc
-- statement:
--   For every fermionic Lee-Yang Hamiltonian (Definition 1), every $\epsilon>0$ and $M\ge1$: let $\tilde{\mathcal Z}_\epsilon(u,y,z)$ be $\mathcal Z_\epsilon(H,u)$ of Eq. (39) in which, in every layer $m$, $T_k$ is replaced by $[(1-y)I+\sqrt{\epsilon U_k}(1+y)r_k][(1-z)I+\sqrt{\epsilon U_k}(1+z)s_k]$ with its own variables $(y,z)=(y_{m,k},z_{m,k})$ and $T_k^\dagger$ by $[(1-y')I+\sqrt{\epsilon U_k}(1+y')s_k^\dagger][(1-z')I+\sqrt{\epsilon U_k}(1+z')r_k^\dagger]$ with its own variables $(y'_{m,k},z'_{m,k})$. If all $u_{i,m}$, $y_{m,k}$, $z_{m,k}$, $y'_{m,k}$, $z'_{m,k}$ have modulus $<1$, then $\tilde{\mathcal Z}_\epsilon(u,y,z)\ne0$.
--
--   Differences from the source:
--   - reading: Π_k T_k T_k† and 'a similar expression but with s_k†, r_k† instead of r_k, s_k' → Π_k (R(y,z; r_k, s_k) R(y′,z′; s_k†, r_k†)) in increasing k; reason: same order as Eq. (39) in Theorem 7; s_k† takes the place of r_k and r_k† that of s_k
--   - encoding: ϵ := β/M → ϵ any positive real, M ≥ 1; reason: the polynomial depends on ϵ and M only
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
--   - encoding: r_k, s_k ∈ 𝒬, finitely many terms → QOp N records a sign and an orthonormal pair (v, w) (star v ⬝ᵥ v = 1, star w ⬝ᵥ w = 1, star v ⬝ᵥ w = 0); the terms are indexed by Fin K, K = 0 allowed; reason: same set 𝒬; different terms use unrelated pairs as in the paper
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Lemma 6, p. 12

import Definitions.hex_9a.hex_79.Def_FermiLeeYang_Trotter
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Lemma 6.** For every Hamiltonian of Definition 1, every `ϵ > 0` and `M ≥ 1`, the polynomial
`𝒵̃_ϵ(u, y, z)` (Eq. (39) with every occurrence of `T_k` and of `T_k†` in every layer replaced by
(41) with its own pair of variables) is nonzero when all variables `u`, `y`, `z` lie in the open unit
disc (arXiv:2609.23942v2, Lemma 6, p. 12). -/
theorem lemma_6 {N : ℕ} (d : LYHam N) (ϵ : ℝ) (hϵ : 0 < ϵ) (M : ℕ) (hM : 1 ≤ M)
    (u : Fin N → Fin M → ℂ) (y z y' z' : Fin M → Fin d.K → ℂ)
    (hu : ∀ i m, ‖u i m‖ < 1) (hy : ∀ m k, ‖y m k‖ < 1) (hz : ∀ m k, ‖z m k‖ < 1)
    (hy' : ∀ m k, ‖y' m k‖ < 1) (hz' : ∀ m k, ‖z' m k‖ < 1) :
    d.trotterAux ϵ M u y z y' z' ≠ 0 := by sorry

end FermiLeeYang
