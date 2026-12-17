-- Prove2me | Theorems.hex_42.hex_94.Thm_FrictionAuction_lemma_6_8
-- name    : FrictionAuction.lemma_6_8
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:31:51.840017+00:00
-- url     : https://prove2.me/theorems/4294e679-ee0e-501d-bf6e-6676b541f7cc
-- title:
--   Lemma 6.8 — the scaled Lyapunov function is scaled polyhedral L♮-convex w.r.t. β⁻¹
-- statement:
--   Under Assumption 4.1, the scaled Lyapunov function $\tilde L$ of (17), as a function $\mathbb R^M_+\to\mathbb R\cup\{+\infty\}$, is scaled polyhedral L$^\natural$-convex with respect to $\beta^{-1}=(1/\beta_j)_j$ (Definition 6.7): its domain is nonempty, its epigraph over $\mathbb R^M_+$ is a polyhedron, and $\tilde L(p)+\tilde L(p')\ge\tilde L((p-\lambda\beta^{-1})\vee p')+\tilde L(p\wedge(p'+\lambda\beta^{-1}))$ for all $p,p'\in\mathbb R^M_+$ and $\lambda\ge0$.
--
--   Differences from the source:
--   - encoding: buyers N = {1,…,n} with n ≥ 2, goods M = {1,…,m}, bundles in [0,s]_Z, valuations v_i : [0,s]_Z → R_+, prices in R^M_+ → finite types N with 2 ≤ |N| and M; bundles M → ℤ in box s; v_i : (M → ℤ) → ℝ, used only on box s; prices M → ℝ with explicit hypotheses 0 ≤ p_j; reason: Lean convention; every market of the paper is an instance, and values of v_i off the box never enter a statement
--   - encoding: v_i M♮-concave on [0,s]_Z (Definition 2.1) → the published DiscreteConvex.EconomicEquilibrium.MNaturalConcave of the extension of v_i by ⊥ (−∞) off the box; reason: same exchange axiom: for x, x' in the box the exchanged bundles x − χ_j + χ_k, x' + χ_j − χ_k stay in the box, and the published definition's nonempty-domain clause holds because 0 is in the box
--   - encoding: q_ij : R_+ → R_+ continuous, piecewise-linear, strictly increasing, q_ij(0) = 0, with right derivative q'_ij → q_ij : ℝ → ℝ continuous and strictly increasing on [0, ∞), q_ij(0) = 0, affine on finitely many consecutive intervals starting at 0; q'_ij(t) = derivWithin q_ij (Ici t) t; reason: Lean convention; values at negative arguments never enter a statement, and footnote 4 (p. 5) reads piecewise-linear as finitely many breakpoints and slopes
--   - reading: for each i and j some κ ∈ R_+ has q_ij(κ) = v_i(χ_j) → required only for goods j with s_j ≥ 1; reason: v_i(χ_j) is undefined when s_j = 0 because χ_j is not in [0,s]_Z; for s_j ≥ 1 the condition is the paper's
--   - encoding: g : R^M_+ → R ∪ {+∞}; epigraph {(p, K) : p ∈ R^M_+, K ∈ R, g(p) ≤ K} a polyhedron → g : (M → ℝ) → WithTop ℝ used on R^M_+; the epigraph is the solution set of finitely many linear inequalities in (p, K); reason: Lean convention; L̃ is real-valued and enters through the coercion to WithTop ℝ
-- source:
--   Oki and Sato, Ascending Auctions for Combinatorial Markets with Frictions: A Unified Framework via Discrete Convex Analysis, arXiv:2604.10563v3, Lemma 6.8, p. 24

import Mathlib
import Definitions.hex_b4.hex_8c.Def_FrictionAuction_Lyapunov

namespace FrictionAuction

/-- **Lemma 6.8** (Oki and Sato, arXiv:2604.10563v3, Lemma 6.8, p. 24). Under Assumption 4.1, the
scaled Lyapunov function `L̃` (17), restricted to `ℝ^M_+`, is scaled polyhedral L♮-convex with
respect to `β^{-1}` (Definition 6.7).

**Formalization Note.** `L̃` is real-valued, viewed as `ℝ ∪ {+∞}`-valued through `WithTop ℝ`;
`β^{-1}` is `j ↦ (β_j)⁻¹`. -/
theorem lemma_6_8 {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (α : N → ℝ) (β : M → ℝ) (hA : Assumption41 mk α β) :
    IsScaledPolyhedralLNatConvex (fun p => ((scaledLyapunov mk α β p : ℝ) : WithTop ℝ))
      (fun j => (β j)⁻¹) := by sorry

end FrictionAuction
