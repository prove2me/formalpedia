-- Prove2me | Theorems.hex_02.hex_7f.Thm_HHWYDecoupling_lemma_2_1
-- name    : HHWYDecoupling.lemma_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:38.016832+00:00
-- url     : https://prove2.me/theorems/027f1d23-51af-5e84-ac87-bc62dcacf0d5
-- title:
--   Lemma 2.1 — $\|\rho-\sigma\|_1\le2\|c\rho-\sigma\|_1$ for density matrices $\rho,\sigma$ and every real $c$
-- statement:
--   For any two density matrices $\rho,\sigma$ on the same finite-dimensional space and any $c\in\mathbb R$,
--   $$\|\rho-\sigma\|_1\le2\,\|c\rho-\sigma\|_1,$$
--   where $\|X\|_1$ is the sum of the singular values of $X$.
--
--   Differences from the source: none.
-- source:
--   Hayden, Horodecki, Winter, Yard, A decoupling approach to the quantum capacity, arXiv:quant-ph/0702005v2, Lemma 2.1, p. 4

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm

open Matrix

namespace HHWYDecoupling

/-- **Lemma 2.1**, arXiv:quant-ph/0702005v2, p. 4. For any two density matrices `ρ, σ` and any
`c ∈ ℝ`, `‖ρ − σ‖₁ ≤ 2 ‖cρ − σ‖₁`. -/
theorem lemma_2_1 {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hσ : QAlgorithms.IsDensityMatrix σ) (c : ℝ) :
    WildeQIT.traceNorm (ρ - σ) ≤ 2 * WildeQIT.traceNorm ((c : ℂ) • ρ - σ) := by sorry

end HHWYDecoupling
