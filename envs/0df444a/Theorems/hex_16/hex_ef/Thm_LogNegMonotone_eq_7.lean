-- Prove2me | Theorems.hex_16.hex_ef.Thm_LogNegMonotone_eq_7
-- name    : LogNegMonotone.eq_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:54.120601+00:00
-- url     : https://prove2.me/theorems/16eff15d-1401-5c60-92c6-0c616213cd93
-- title:
--   Eq. (7) — $\operatorname{tr}|\Psi(X)|\le\operatorname{tr}\Psi(|X|)$ for every positive linear map $\Psi$ and Hermitian $X$
-- statement:
--   Let $\Psi$ be a $\mathbb C$-linear map from $n\times n$ to $m\times m$ complex matrices that maps positive semidefinite matrices to positive semidefinite matrices. $\Psi$ need not be completely positive or trace preserving. Then for every Hermitian $X$,
--   $$\operatorname{tr}|\Psi(X)| \;=\; \|\Psi(X)\|_1\;\le\;\operatorname{tr}\Psi(|X|),\qquad |X|=\sqrt{X^\dagger X}.$$
--
--   Differences from the source:
--   - generalization: Ψ a completely positive PPT operation applied to a state ρ (the sentence before Eq. (7)) → any positive ℂ-linear map Ψ between matrix spaces of any finite dimensions, applied to any Hermitian X; reason: the derivation uses only the linearity of Ψ and that it maps positive operators to positive operators, and Eq. (8) applies it to Ψ_i^Γ and ρ^Γ, which is Hermitian but not positive; a CP-PPT map applied to a state is a special case
--   - encoding: tr|Ψ(ρ)| and tr Ψ(|ρ|) → traceNorm (Ψ X) = Re tr √(Ψ(X)†Ψ(X)) and Re tr Ψ(|X|); reason: Ψ(X) is Hermitian, so tr|Ψ(X)| is its trace norm; Ψ(|X|) is positive semidefinite, so its trace is real
-- source:
--   arXiv:quant-ph/0505071v2, Eq. (7) (proof of the Lemma, p. 3)

import Mathlib
import Definitions.hex_14.hex_6d.Def_LogNegMonotone_Operations

open scoped Matrix ComplexOrder

noncomputable section

namespace LogNegMonotone

open QAlgorithms

/-- arXiv:quant-ph/0505071v2, Eq. (7) (proof of the Lemma, p. 3): for every positive linear map
`Ψ` (not necessarily completely positive nor trace preserving) and every Hermitian matrix `X`,
`tr|Ψ(X)| ≤ tr Ψ(|X|)`, where `tr|Y| = ‖Y‖₁` and `|X| = √(X†X)`. -/
theorem eq_7 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (hΨ : IsPositiveMap Ψ)
    (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    traceNorm (Ψ X) ≤ (Ψ (matAbs X)).trace.re := by sorry

end LogNegMonotone
