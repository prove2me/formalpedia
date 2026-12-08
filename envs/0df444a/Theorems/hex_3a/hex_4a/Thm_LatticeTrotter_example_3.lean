-- Prove2me | Theorems.hex_3a.hex_4a.Thm_LatticeTrotter_example_3
-- name    : LatticeTrotter.example_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:49.295421+00:00
-- url     : https://prove2.me/theorems/3a4a364f-05e9-5f24-9f62-009d9561cbd5
-- title:
--   Example 3: $\mathscr S_{2k}$ is an $(s,p,u)$-formula with $s\le2\cdot5^{k-1}$, $p=2k$, $u=1$
-- statement:
--   For every $k\ge1$ the $(2k)$th-order Suzuki formula $\mathscr S_{2k}$ of Eq. (2) (with $A$ in the role of $H_{\mathrm{odd}}$ and $B$ of $H_{\mathrm{even}}$) is an $(s,p,u)$-formula with $s\le2\cdot5^{k-1}$, $p=2k$ and $u=1$: there is a canonical product formula with $s\le2\cdot5^{k-1}$ stages and coefficients $|a_j|,|b_j|\le1$ such that $\mathscr S_{2k}(t)=(e^{-itb_sB}e^{-ita_sA})\cdots(e^{-itb_1B}e^{-ita_1A})$ for all operators $A,B$ and all real $t$, and this canonical formula has order $2k$ for every pair of Hermitian operators $A,B$ (of every finite dimension). The order clause is Suzuki's theorem and is part of the claim.
--
--   Differences from the source:
--   - generalization: S_{2k} is a canonical formula for H = A + B with A, B Hermitian → the equality S_{2k}(t) = F.eval A B t holds for every pair of square matrices of every dimension Fin d; reason: the equality is an algebraic identity (merging adjacent exponentials of the same operator); restricting to Hermitian pairs gives the source
--   - encoding: (s, p, u)-formula: s stages, order p for any H = A + B, u ≥ max |coefficients| → ∃ F : Formula with F.s ≤ 2·5^{k−1}, F.CoeffBound 1 and F.HasOrder (2k) (order 2k for every pair of Hermitian matrices of every finite dimension); reason: Definition 1 with order as a property of the coefficients (p. S3: "holds for any H = A + B"); s ≤ 2·5^{k−1} as printed
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Example 3, Supplementary Material p. S2 (PDF 9)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_83.hex_c3.Def_LatticeTrotter_Formulas

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Example 3 ((2k)th-order formula; arXiv:1901.00564v2, Supplementary Material p. S2, PDF 9).
The `(2k)`th-order Suzuki formula `S_{2k}` of Eq. (2) is an `(s, p, u)`-formula with
`s ≤ 2·5^{k−1}`, `p = 2k` and `u = 1`: there is a canonical formula with at most `2·5^{k−1}`
stages and coefficients in `[−1, 1]` that equals `S_{2k}(t)` for every pair of operators and every
`t`, and has order `2k` for every pair of Hermitian operators. -/
theorem example_3 (k : ℕ) (hk : 1 ≤ k) :
    ∃ F : Formula, F.s ≤ 2 * 5 ^ (k - 1) ∧ F.CoeffBound 1 ∧
      (∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ) (t : ℝ), S2k A B k t = F.eval A B t) ∧
      F.HasOrder (2 * k) := by sorry

end LatticeTrotter
