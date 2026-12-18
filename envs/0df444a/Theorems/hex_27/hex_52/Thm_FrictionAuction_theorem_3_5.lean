-- Prove2me | Theorems.hex_27.hex_52.Thm_FrictionAuction_theorem_3_5
-- name    : FrictionAuction.theorem_3_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:02.657801+00:00
-- url     : https://prove2.me/theorems/2752523c-5166-5437-9608-68023d1e1904
-- title:
--   Theorem 3.5 — GS&LAD for minimal and maximal demand bundles
-- statement:
--   For any two price vectors $p\le p'$ in $\mathbb R^M_+$ and every buyer $i$:
--   (i) for any $x_i\in\check D_i(p)$ (resp. $\hat D_i(p)$) there is $x'_i\in\check D_i(p')$ (resp. $\hat D_i(p')$) with $x_{ij}\le x'_{ij}$ for all $j$ with $p_j=p'_j$, and $x_i(M)\ge x'_i(M)$;
--   (ii) for any $x'_i\in\check D_i(p')$ (resp. $\hat D_i(p')$) there is $x_i\in\check D_i(p)$ (resp. $\hat D_i(p)$) with the same two properties.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Theorem 3.5, p. 10

import Mathlib
import Definitions.hex_62.hex_3a.Def_FrictionAuction_Market

namespace FrictionAuction

/-- **Theorem 3.5** (Oki and Sato, arXiv:2604.10563v3, Theorem 3.5, p. 10). GS&LAD for minimal
and maximal demand bundles. For any two price vectors `p, p' ∈ ℝ^M_+` with `p ≤ p'` and every
buyer `i`:
(i) for any `x ∈ Ď_i(p)` (resp. `D̂_i(p)`) there is `x' ∈ Ď_i(p')` (resp. `D̂_i(p')`) with
`x_j ≤ x'_j` for every `j` with `p_j = p'_j`, and `x(M) ≥ x'(M)`;
(ii) for any `x' ∈ Ď_i(p')` (resp. `D̂_i(p')`) there is `x ∈ Ď_i(p)` (resp. `D̂_i(p)`) with the
same two properties.

**Formalization Note.** The four claims (minimal / maximal, (i) / (ii)) are the four conjuncts. -/
theorem theorem_3_5 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p p' : M → ℝ) (hp : ∀ j, 0 ≤ p j) (hpp' : p ≤ p') (i : N) :
    (∀ x ∈ minDemand mk i p, ∃ x' ∈ minDemand mk i p',
        (∀ j, p j = p' j → x j ≤ x' j) ∧ setSum x' Finset.univ ≤ setSum x Finset.univ) ∧
    (∀ x ∈ maxDemand mk i p, ∃ x' ∈ maxDemand mk i p',
        (∀ j, p j = p' j → x j ≤ x' j) ∧ setSum x' Finset.univ ≤ setSum x Finset.univ) ∧
    (∀ x' ∈ minDemand mk i p', ∃ x ∈ minDemand mk i p,
        (∀ j, p j = p' j → x j ≤ x' j) ∧ setSum x' Finset.univ ≤ setSum x Finset.univ) ∧
    (∀ x' ∈ maxDemand mk i p', ∃ x ∈ maxDemand mk i p,
        (∀ j, p j = p' j → x j ≤ x' j) ∧ setSum x' Finset.univ ≤ setSum x Finset.univ) := by sorry

end FrictionAuction
