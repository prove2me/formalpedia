-- Prove2me | Theorems.hex_1a.hex_93.Thm_IdentifyControl_khot_regev_weighted_gap
-- name    : IdentifyControl.khot_regev_weighted_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:47:20.988736+00:00
-- url     : https://prove2.me/theorems/1a9384ae-ec61-5b09-8e68-68d817f8506f
-- title:
--   Khot–Regev, Section 4 ($k=2$): under UGC, weighted vertex covers $\le(\tfrac12+\delta)W$ vs $\ge(1-\delta)W$ is NP-hard
-- statement:
--   This is the reduction of Section 4 of Khot and Regev, for graphs ($k=2$), in its weighted form.
--
--   Assume the Unique Games Conjecture, in the form $\mathrm{UGC}$ used throughout this mission. Let $\delta>0$. For every finite nonempty alphabet $\Sigma$ and every language $L\subseteq\Sigma^*$ in $\mathrm{NP}$, there is a polynomial-time map $x\mapsto(G_x,w_x)$. Here $G_x=(V_x,E_x)$ is an undirected loopless multigraph and $w_x:V_x\to\mathbb N$ is a vertex weight of positive total weight $W_x=\sum_v w_x(v)$. The map satisfies:
--
--   1. if $x\in L$, then $G_x$ has a vertex cover $C$ with $w_x(C)\le\left(\tfrac12+\delta\right)W_x$, i.e. an independent set of weight at least $\left(\tfrac12-\delta\right)W_x$;
--   2. if $x\notin L$, then every vertex cover $C$ of $G_x$ has $w_x(C)\ge(1-\delta)W_x$, i.e. every independent set has weight at most $\delta W_x$.
--
--   In Khot and Regev's words (Section 4): "In the YES case, the hypergraph produced by the reduction contains an independent set of weight $1-\frac1k-2\varepsilon$ and in the NO case, the hypergraph contains no independent set of weight $\delta$." Their weights are $\frac1{|X|}\mu_p(F)$ with bias $p=\frac12-\varepsilon$. For rational $\varepsilon$ these are rational, so after scaling by a common denominator they are the natural-number weights used here. Removing the weights, by the standard technique the paper cites, gives `IdentifyControl.khot_regev_gap`.
--
--   **Formalization Note** A graph is coded as a Set Cover instance whose points are the edges and whose subsets are the vertices, with every point in exactly two subsets (`VC.IsGraph`). The weights form a list $w$ indexed like the vertices. The code of the pair is the code of the instance followed by each weight in unary (`some true` repeated, then `none`). The weight of a cover $C$ is $\sum_{i\in C} w_i$.
-- source:
--   Khot, Regev, Vertex cover might be hard to approximate to within 2-epsilon, J. Comput. Syst. Sci. 74(3) (2008) 335-349; https://cs.nyu.edu/~khot/papers/vc_hard.pdf, Section 4 (first paragraph and Sections 4.1-4.3: weighted hypergraph on X x P(R), weights mu_p(F)/|X|, YES case IS weight >= 1-1/k-2eps, NO case no IS of weight delta), case k = 2, combined with Theorem 3.2 (Conjecture 2.2 implies Conjecture 3.1).

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_6b.hex_3f.Def_IdentifyControl_Complexity
import Definitions.hex_9c.hex_69.Def_IdentifyControl_VertexCover

set_option autoImplicit false

namespace IdentifyControl

theorem khot_regev_weighted_gap (hUGC : UGC) (δ : ℝ) (hδ : 0 < δ) :
    ∀ (Sym' : Type) [Fintype Sym'] [Nonempty Sym'] (L : CookPvsNP.Lang Sym'),
      L ∈ CookPvsNP.NP Sym' →
        ∃ red : List Sym' → SetCoverThreshold.SetCover.SCInstance × List ℕ,
          CookPvsNP.PolyTimeComputable (fun x => (red x).1.encode ++
            (red x).2.flatMap (fun a => List.replicate a (some true) ++ [none])) ∧
          ∀ x, VC.IsGraph (red x).1 ∧ (red x).2.length = (red x).1.sets.length ∧ 0 < (red x).2.sum ∧
            (x ∈ L → ∃ C, (red x).1.IsCover C ∧
              ((∑ i ∈ C, (red x).2.getD i.val 0 : ℕ) : ℝ) ≤ (1 / 2 + δ) * (red x).2.sum) ∧
            (x ∉ L → ∀ C, (red x).1.IsCover C →
              (1 - δ) * (red x).2.sum ≤ ((∑ i ∈ C, (red x).2.getD i.val 0 : ℕ) : ℝ)) := by sorry

end IdentifyControl
