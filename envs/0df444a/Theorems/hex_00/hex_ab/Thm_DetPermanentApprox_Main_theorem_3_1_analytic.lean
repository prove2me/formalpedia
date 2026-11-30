-- Prove2me | Theorems.hex_00.hex_ab.Thm_DetPermanentApprox_Main_theorem_3_1_analytic
-- name    : DetPermanentApprox.Main.theorem_3_1_analytic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:31:12.596213+00:00
-- url     : https://prove2.me/theorems/00ab6417-b599-4bc2-80cc-2c2f8c110eb7
-- title:
--   Theorem 3.1 (analytic part): convex rational upper surrogate for $\log Z_G$
-- statement:
--   This is the analytic half of Theorem 3.1, stated for an arbitrary finite simple graph.
--
--   Let $G=(V,E)$ be a finite simple graph with $N=|V|\ge 2$, let $K\ge 1$ be rational and $0<\eta\le 1$. Let $m=m(K,\eta)$ be the truncation degree $m=\min\{j: 2\beta_jK\le\eta\}$ of (3.5), where $\beta_j=400Kq^{j+1}/(1-q)$ and $q=8K/(8K+1)$, and let $U=T_m+\beta_m W$ be the surrogate polynomial ($U=0$ if $E=\emptyset$), where $T_m$ is the Taylor polynomial of $z\mapsto\log Z_G(\tau(z)w)$ evaluated at $z_\star=4K/(4K+1)$ and $W(w)=\sum_e w_e$. Let
--
--   $$D_K=\Big\{y\in\mathbb R^E:\ \sum_{e\ni v}e^{y_e}\le K\text{ for every }v\in V\Big\}.$$
--
--   Then there is an absolute constant $c>0$ such that
--
--   1. $m\le cK\log(2K/\eta)$ and $\deg U\le m$;
--   2. $y\mapsto U(e^y)$ is convex on $D_K$;
--   3. for every $y\in D_K$,
--   $$0\le U(e^y)-\log Z_G(e^y)\le \eta N/2 .$$
--
--   These are exactly the analytic clauses of Theorem 3.1 (the computational clauses are separate). They are what the convex minimization in Section 4 and Appendix A uses: convexity of the surrogate objective on the degree-bounded region, and the two-sided comparison with $\log Z_G$.
--
--   **Formalization Note** The graph is an arbitrary finite simple graph on finite types $V,E$ (the milestone uses $\mathrm{Fin}\,N$, $\mathrm{Fin}\,d$); this is needed to apply the result to the bipartite support graph of a matrix, whose vertex type is $\mathrm{Fin}\,n\oplus\mathrm{Fin}\,n$.
-- source:
--   Vishesh Jain, Dingding Dong, STOC 2027 submission #704 (October 2026), Theorem 3.1, p. 11, with its proof on p. 13 (deduction from Lemma 3.3 and (3.5)); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/704.pdf

import Mathlib
import Definitions.hex_7a.hex_6a.Def_DetPermanentApprox_Main_Surrogate

namespace DetPermanentApprox.Main
theorem theorem_3_1_analytic :
    ∃ c : ℝ, 0 < c ∧ ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : Graph V E), IsSimple G → 2 ≤ Fintype.card V →
      ∀ K : ℚ, 1 ≤ K → ∀ η : ℝ, 0 < η → η ≤ 1 →
      (truncationDegree K η : ℝ) ≤ c * (K : ℝ) * Real.log (2 * (K : ℝ) / η) ∧
      (surrogate G K η).totalDegree ≤ truncationDegree K η ∧
      ConvexOn ℝ (degreeRegion G (K : ℝ)) (fun y => evaluate (surrogate G K η) (expWeights y)) ∧
      (∀ y ∈ degreeRegion G (K : ℝ),
        0 ≤ evaluate (surrogate G K η) (expWeights y) - Real.log (Z G (expWeights y)) ∧
        evaluate (surrogate G K η) (expWeights y) - Real.log (Z G (expWeights y)) ≤
          η * Fintype.card V / 2) := by sorry
end DetPermanentApprox.Main
