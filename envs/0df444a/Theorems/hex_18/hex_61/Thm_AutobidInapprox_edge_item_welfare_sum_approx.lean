-- Prove2me | Theorems.hex_18.hex_61.Thm_AutobidInapprox_edge_item_welfare_sum_approx
-- name    : AutobidInapprox.edge_item_welfare_sum_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:54:49.170014+00:00
-- url     : https://prove2.me/theorems/1861dc78-e0d5-5590-bb67-4f0b65a0a1a8
-- title:
--   Edge-item welfare $(1+\epsilon)|E|$ under $\beta$-approximate equilibria (bound (9))
-- statement:
--   This is the edge-item term $(1+\epsilon)|E|$ of the welfare bound (9) and of the matching lower bound after it (Section 3.3), stated for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). In the paper this term is "the total value obtained by the edge autobidders for winning the edge items".
--
--   Let $E$ be a finite set of edges, and suppose the instance contains, for every $e\in E$, an edge gadget (Tables 4 and 5):
--
--   - an edge autobidder $E_e$ values its edge item $e$ at $1+\epsilon$;
--   - the label autobidders $c_{e,\sigma}$ value $e$ at $1/M$;
--   - every other autobidder values $e$ at $0$.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $\epsilon>0$ and $\beta(1+\epsilon)<\epsilon$. Then
--
--   $$
--   \sum_{e\in E}\sum_{i}x_{i,e}\,v_{i,e}\ =\ (1+\epsilon)\,|E|.
--   $$
--
--   Every edge item is won in full by its edge autobidder. This fixed contribution of $(1+\epsilon)|E|$ appears in both the completeness and the soundness welfare bounds. The two bounds differ only in the incumbent-item term, between roughly $|E|$ and roughly $\delta_{\mathrm{LC}}|E|$, and that difference is the source of the factor-$2$ welfare gap of Theorem 3.14.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, welfare bound (9) and the lower bound after it (p. 16), second term (1+ε)|E|; Table 4 (p. 14); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Edge-item welfare under approximate equilibria** (arXiv:2602.09110v1, second term
`(1 + ε)|E|` of the welfare bound (9) and of the lower bound after it, p. 16, with Table 4;
Definition 2.5 and Remark 2.7). Let an instance contain one edge gadget for every edge `e` of a
finite set `E`, and let `(m, x)` be a `β`-approximate autobidding equilibrium with
`β(1 + ε) < ε`. Then the total value collected on the edge items is exactly `(1 + ε)|E|`: every edge
item is won in full by its edge autobidder, who values it at `1 + ε`. -/
theorem edge_item_welfare_sum_approx {N S L E : Type} [Fintype N] [Fintype S] [Fintype E]
    (I : Instance N S) (ε β : ℝ) (edgeB incB : E → N) (c : E → L → N)
    (edgeItem incItem : E → S)
    (hG : ∀ e, EdgeGadget I ε (edgeB e) (incB e) (c e) (edgeItem e) (incItem e))
    (hε : 0 < ε) (hβ : β * (1 + ε) < ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    ∑ e, ∑ i, x i (edgeItem e) * I.val i (edgeItem e) = (1 + ε) * Fintype.card E := by
  sorry

end AutobidInapprox
