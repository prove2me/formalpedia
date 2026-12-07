-- Prove2me | Theorems.hex_06.hex_98.Thm_StabExtentRank_lemma_2_2
-- name    : StabExtentRank.lemma_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:19.154701+00:00
-- url     : https://prove2.me/theorems/0698bb9a-a351-585d-bf1a-32f02da812a7
-- title:
--   Lemma 2.2 — Pauli trace and transpose identities
-- statement:
--   For phase-free Pauli classes $p,q\in\bar{\mathcal P}_n$ with Hermitian representatives $W_p,W_q\in\{I,X,Y,Z\}^{\otimes n}$ and $N=2^n$,
--   $$\operatorname{Tr}(W_pW_q)=\begin{cases}N,&p=q,\\0,&p\ne q,\end{cases}\qquad W_p^{T}=\tau_pW_p,\quad\tau_p\in\{\pm1\}.$$
--
--   The trace identity makes the Paulis an orthogonal operator basis; it is the computation behind the projector formulas of the code-merging argument.
--
--   Differences from the source:
--   - encoding: phase-free class p and its representative W_p → p = (x, z) ∈ 𝔽₂^{2n} and W_p = ⊗ᵢ i^{xᵢzᵢ} X^{xᵢ} Z^{zᵢ}; reason: the identification P̄_n ≅ 𝔽₂^{2n} of Definition 2.1; same classes and representatives
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma 2.2, p. 7

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma 2.2 (Pauli trace and transpose identities; arXiv:2610.06819v1, p. 7).
`Tr(W_p W_q) = N` if `p = q` and `0` otherwise, with `N = 2^n`; and `W_pᵀ = τ_p W_p` with
`τ_p ∈ {±1}`. -/
theorem lemma_2_2 (n : ℕ) :
    (∀ p q : PBar n, (pauliW p * pauliW q).trace = if p = q then (2 : ℂ) ^ n else 0) ∧
    (∀ p : PBar n, ∃ τ : ℂ, (τ = 1 ∨ τ = -1) ∧ (pauliW p)ᵀ = τ • pauliW p) := by sorry

end StabExtentRank
