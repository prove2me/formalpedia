-- Prove2me | Theorems.hex_0f.hex_58.Thm_AgnosticTNS_Aux_L511_lemma_5_11
-- name    : AgnosticTNS.Aux.L511.lemma_5_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:08:02.191126+00:00
-- url     : https://prove2.me/theorems/0f58eaa8-ab38-5341-8a75-9d234d1b0e54
-- title:
--   Lemma 5.11: $\mathrm{cc}(G)\le\mathrm{tw}(L(G))\le2\,\mathrm{cc}(G)$
-- statement:
--   This is Lemma 5.11 (Contraction complexity and the line graph), Eq. (5.26), of Caro–McHugh–Strelchuk.
--
--   Let $G$ be a connected simple graph and let $L(G)$ be its line graph. The vertices of $L(G)$ are the edges of $G$, and two of them are adjacent when they share an endpoint. A tree decomposition of $L(G)$ is a finite tree $\mathcal T$ with bags $B_s\subseteq E(G)$ such that:
--
--   1. every edge of $G$ lies in some bag;
--   2. any two edges of $G$ sharing an endpoint lie together in some bag;
--   3. for each edge $e$, the nodes whose bags contain $e$ induce a connected subtree of $\mathcal T$.
--
--   Its width is $\max_s|B_s|-1$, and $\operatorname{tw}(L(G))$ is the minimum width over all tree decompositions of $L(G)$. Then
--   $$
--   \operatorname{cc}(G)\ \le\ \operatorname{tw}(L(G))\ \le\ 2\,\operatorname{cc}(G),
--   $$
--   where $\operatorname{cc}(G)$ is the contraction complexity of Definition 5.4.
--
--   The first inequality makes treewidth algorithms on $L(G)$ usable for finding good contraction sequences (Corollary 5.12). The second shows this loses at most a factor of two.
--
--   **Formalization Note** $\operatorname{tw}(L(G))$ is written out inline as the least $k$ such that a tree decomposition of $L(G)$ on some finite index type has all bags of size at most $k+1$. $\operatorname{cc}$ is the platform definition `AgnosticTNS.Supplement.cc`. The hypothesis "at least two vertices" of the paper is not needed.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Lemma 5.11, Eq. (5.26), and its proof, pp.44-45; Markov–Shi [MS08, Proposition 4.2]

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
open Classical
open AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.L511

theorem lemma_5_11 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    cc G ≤ sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} ∧
    sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)} ≤ 2 * cc G := by sorry

end AgnosticTNS.Aux.L511
