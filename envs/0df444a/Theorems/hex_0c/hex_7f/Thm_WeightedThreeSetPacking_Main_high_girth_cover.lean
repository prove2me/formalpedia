-- Prove2me | Theorems.hex_0c.hex_7f.Thm_WeightedThreeSetPacking_Main_high_girth_cover
-- name    : WeightedThreeSetPacking.Main.high_girth_cover
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T17:16:13.136268+00:00
-- url     : https://prove2.me/theorems/0c7f58a5-37f2-5327-8c5d-afeed94a5139
-- title:
--   High-girth sheet coverings exist (Arkin–Hassin reduction)
-- statement:
--   Let $G$ be a finite simple graph with vertex weights $w$ and two distinguished vertex sets $A$ and $O$. For every $\gamma\in\mathbb N$ there are an integer $M\ge1$ and a finite graph $\tilde G$ with a map $\varpi:V(\tilde G)\to V(G)$ such that:
--
--   1. every vertex of $G$ has exactly $M$ preimages;
--   2. weights and membership in $A$ and $O$ are pulled back along $\varpi$;
--   3. $\varpi$ is a covering projection: for every $\tilde x$, $\varpi$ maps the neighbors of $\tilde x$ bijectively onto the neighbors of $\varpi(\tilde x)$;
--   4. the girth of $\tilde G$ exceeds $\gamma$.
--
--   This is the graph-theoretic content of the Arkin–Hassin duplication-and-crossing reduction. It lets the layered exchange analysis treat bounded exchange structures as trees, and Lemma 4.1 transfers bounds back along the covering projection.
--
--   **Formalization Note** The covering is the predicate `SheetCover`; the girth is Mathlib's extended girth `egirth`, which is $\infty$ for forests.
-- source:
--   Tong and Xu, Breaking the √3 Barrier for Maximum Weighted 3-Set Packing, arXiv:2610.10036v1, §3.1 (The Arkin–Hassin high-girth reduction), pp. 7–8; Arkin–Hassin, On local search for weighted k-set packing, Math. Oper. Res. 23(3), 1998, Lemma 7; Thiery, PhD thesis (QMUL 2023), Lemma 2.5.7

import Definitions.hex_23.hex_fa.Def_WeightedThreeSetPacking_Main_Cover

namespace WeightedThreeSetPacking.Main

/-- Arkin and Hassin [AH98, Lemma 7], as used by Tong and Xu (arXiv:2610.10036v1, §3.1, pp. 7–8)
and Thiery [Thi23, Lemma 2.5.7]: every finite weighted conflict graph has a finite
weight-preserving sheet covering of arbitrarily large girth. -/
theorem high_girth_cover {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V) (γ : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (E : Analysis W) (p : W → V) (M : ℕ),
      SheetCover D E p M ∧ (γ : ℕ∞) < E.graph.egirth := by sorry

end WeightedThreeSetPacking.Main
