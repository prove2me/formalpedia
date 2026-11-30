-- Prove2me | Theorems.hex_15.hex_2e.Thm_PhyloCSP_theorem_3_2_ii_approx
-- name    : PhyloCSP.theorem_3_2_ii_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:50:51.757252+00:00
-- url     : https://prove2.me/theorems/152edc3e-deae-412e-baa8-b6c7153ab8f0
-- title:
--   Theorem 3.2(ii), approximation part — consistent transformations are TV-limits of finite mixtures of basic transformations
-- statement:
--   This is the approximation statement of Theorem 3.2(ii), without the consequence for guarantees.
--
--   Let $F$ be a consistent tree transformation, let $k\ge 0$ be an integer and let $\delta>0$. Then there is a tree transformation $G$ whose output law is **exactly** a finite mixture of basic transformations (Definition 3.3; templates with unary or binary internal nodes and centrally symmetric orientation laws) such that
--
--   $$
--   d_{\mathrm{TV}}\bigl(F[P],\,G[P]\bigr)\ \le\ \delta
--   $$
--
--   for every input pattern $P$ on a finite leaf set $S\subseteq\mathbb N$ with $|S|\le k$, where $d_{\mathrm{TV}}(\rho,\rho')=\tfrac12\sum_\omega|\rho(\omega)-\rho'(\omega)|$.
--
--   Together with Proposition 3.4 (basic transformations, hence their mixtures, are consistent) and eq. (2), this yields the guarantee bound $p(\Pi,G)\ge p(\Pi,F)-\delta$ of Theorem 3.2(ii) for languages of arity at most $k$.
--
--   **Formalization Note** The mixture is pinned by `IsMixtureOfBasic G m maxV` for some $m$ and maximal template size `maxV`; the restriction $k\ge3$ of the paper is not needed for this form (small $k$ follow from larger ones).
-- source:
--   Makarychev, Approximation Algorithms for Satisfiable Phylogenetic CSPs, STOC 2027 submission #1123, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1123.pdf, Theorem 3.2(ii), p.8 (PDF p.10); quantitative form Theorem 12.1, p.40

import Mathlib
import Definitions.hex_35.hex_0c.Def_PhyloCSP_Consistent
import Definitions.hex_a5.hex_7f.Def_SamplingAC0_tvDist
import Definitions.hex_61.hex_75.Def_PhyloCSP_IsMixtureOfBasic

set_option autoImplicit false

namespace PhyloCSP

theorem theorem_3_2_ii_approx (F : TreeTransformation) (hF : Consistent F) (k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ G : TreeTransformation, (∃ m maxV : ℕ, IsMixtureOfBasic G m maxV) ∧
      ∀ (S : Finset ℕ), S.card ≤ k → ∀ P : Pattern ↥S,
        SamplingAC0.tvDist (F.law S P) (G.law S P) ≤ δ := by sorry

end PhyloCSP
