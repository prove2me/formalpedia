-- Prove2me | Theorems.hex_33.hex_9d.Thm_IDPDilation_klein_reuter_graver_bound
-- name    : IDPDilation.klein_reuter_graver_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:42:52.860338+00:00
-- url     : https://prove2.me/theorems/339dfdcf-3ce4-5b93-afa8-39ed5965ba37
-- title:
--   Bounded primal treedepth and coefficients bound the $\ell_\infty$-Graver complexity (Klein–Reuter; Koutecký–Levin–Onn)
-- statement:
--   Let $d,\Delta\in\mathbb Z_{\ge0}$. There is a bound $U=U(d,\Delta)$, independent of the dimensions, with the following property. Let $A\in\{-\Delta,\dots,\Delta\}^{\rho\times\tau}$ be an integer matrix, with any finite sets of rows and columns, whose primal graph has treedepth at most $d$. The vertices of the primal graph are the columns, and two columns are adjacent when some row is nonzero in both. Then every integer vector $y$ with $Ay=0$ is a sum
--
--   $$y=g^1+\dots+g^p$$
--
--   of integer kernel vectors $Ag^l=0$ that are conformal to $y$ ($g^l_jy_j\ge0$ and $|g^l_j|\le|y_j|$ for every $j$) and satisfy $\|g^l\|_\infty\le U$. Equivalently, the $\ell_\infty$-Graver complexity is bounded:
--
--   $$g_\infty(A)\le U(d,\Delta).$$
--
--   Klein and Reuter show $U=2^{\Delta^{2^{O(d)}}}$ for multistage stochastic matrices. In the proof of Corollary 15 this bound feeds Lemma 14 with the blocks $[C_i,D_i]$.
--
--   **Formalization Note** Primal treedepth at most $d$ is expressed as `IDPDilation.DualTDLe A.transpose d Finset.univ`, the recursive treedepth of the column graph. Only the existence of $U$ is stated; the source's asymptotic bound is not formalized here.
-- source:
--   K.-M. Klein, J. Reuter, Collapsing the Tower — On the Complexity of Multistage Stochastic IPs (SODA 2022 / ACM TALG 2024), ℓ∞-Graver bound for multistage stochastic matrices; also M. Koutecký, A. Levin, S. Onn, A Parameterized Strongly Polynomial Algorithm for Block Structured Integer Programs (ICALP 2018). As used in K. Ligthart, arXiv 2606.30330, Appendix B, p. 36, proof of Corollary 15: 'The ℓ∞-Graver complexity bound by Klein and Reuter [30] for multistage stochastic matrices guarantees that g∞([C_i, D_i]) ≤ U for U = 2^{Δ^{2^{O(d)}}}'.

import Mathlib
import Definitions.hex_4a.hex_1c.Def_IDPDilation_DualTreedepth

open Matrix

namespace IDPDilation

theorem klein_reuter_graver_bound (d Δ : ℕ) : ∃ U : ℕ, ∀ {ρ τ : Type} [Fintype ρ] [Fintype τ]
    [DecidableEq ρ] [DecidableEq τ] (A : Matrix ρ τ ℤ), (∀ i j, |A i j| ≤ (Δ : ℤ)) →
    DualTDLe A.transpose d Finset.univ → ∀ y : τ → ℤ, A *ᵥ y = 0 →
    ∃ gs : List (τ → ℤ),
      (∀ g ∈ gs, A *ᵥ g = 0 ∧ (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (U : ℤ)) ∧
        gs.sum = y := by sorry

end IDPDilation
