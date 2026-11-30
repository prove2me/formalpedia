-- Prove2me | Theorems.hex_10.hex_bd.Thm_AgnosticTNS_Aux_C512_preprocessing_width
-- name    : AgnosticTNS.Aux.C512.preprocessing_width
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:13:37.63679+00:00
-- url     : https://prove2.me/theorems/10bd2cf9-cfd0-583c-aaa7-9cf76f4572eb
-- title:
--   Corollary 5.12: a width-$(2k+1)$ decomposition with $k\le\mathrm{tw}(L(G))$ gives complexity $\le 4\,\mathrm{cc}(G)+1$
-- statement:
--   This is the width analysis in the proof of Corollary 5.12 (Preprocessing for agnostic tomography) of Caro–McHugh–Strelchuk.
--
--   Let $G$ be a connected simple graph with contraction complexity $C^*=\operatorname{cc}(G)$. In the proof, Korhonen's algorithm is run on $L(G)$ for $k=0,1,2,\dots$. For each $k$ it either certifies $\operatorname{tw}(L(G))>k$ or returns a tree decomposition of width at most $2k+1$. Hence the first success occurs at some $k\le\operatorname{tw}(L(G))$, with a decomposition of width at most $2k+1$.
--
--   **Statement.** Let $k\le\operatorname{tw}(L(G))$, and let $(\mathcal T,(B_s)_s)$ be a tree decomposition of $L(G)$ with $|B_s|\le(2k+1)+1$ for every node $s$. Then
--
--   1. $k\le2C^*$;
--   2. there is a contraction sequence of $G$ of complexity at most $4C^*+1$.
--
--   Item 2 is the sequence used in Corollary 5.12; it is obtained from the decomposition by the construction of Lemma 5.11.
--
--   **Formalization Note** $\operatorname{tw}(L(G))$ is written out inline exactly as in `AgnosticTNS.Aux.L511.lemma_5_11`: the least $k$ admitting a tree decomposition of $L(G)$ with bags of size at most $k+1$. The algorithm and its running time (5.29) are not formalized.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 5.12 and its proof ('It succeeds no later than k = tw(L(G)) ≤ 2C*, giving a decomposition of width at most 4C*+1'), p.45

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
open Classical
open AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.C512

theorem preprocessing_width {n : ℕ} {ι : Type} [Fintype ι] (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (T : SimpleGraph ι) (hT : T.IsTree) (B : ι → Finset (Sym2 (Fin n))) (k : ℕ)
    (hk : k ≤ sInf {k : ℕ | ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι)
      (B : ι → Finset (Sym2 (Fin n))),
      T.IsTree ∧ (∀ i, B i ⊆ G.edgeFinset) ∧
      (∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i) ∧
      (∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
        ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i) ∧
      (∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected) ∧
      (∀ i, (B i).card ≤ k + 1)})
    (hsub : ∀ i, B i ⊆ G.edgeFinset)
    (hcov : ∀ e ∈ G.edgeFinset, ∃ i, e ∈ B i)
    (hadj : ∀ e₁ ∈ G.edgeFinset, ∀ e₂ ∈ G.edgeFinset, (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
      ∃ i, e₁ ∈ B i ∧ e₂ ∈ B i)
    (hconn : ∀ e ∈ G.edgeFinset, (T.induce {i | e ∈ B i}).Connected)
    (hwidth : ∀ i, (B i).card ≤ (2 * k + 1) + 1) :
    k ≤ 2 * cc G ∧
    ∃ steps, IsContractionSeq G steps ∧ contrComplexity G steps ≤ 4 * cc G + 1 := by sorry

end AgnosticTNS.Aux.C512
