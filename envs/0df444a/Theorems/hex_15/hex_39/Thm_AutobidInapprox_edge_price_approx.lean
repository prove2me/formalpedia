-- Prove2me | Theorems.hex_15.hex_39.Thm_AutobidInapprox_edge_price_approx
-- name    : AutobidInapprox.edge_price_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:02:25.593346+00:00
-- url     : https://prove2.me/theorems/153962b8-eb3e-5a2d-b5f9-360d5a521cd7
-- title:
--   Edge-item revenue under $\beta$-approximate equilibria: $\ge 1-\beta$ if some $m_{e,\sigma}\ge(1-\beta)M$, $\le(1+\delta)/M$ if all low
-- statement:
--   On p. 14 the paper says: "The price paid by the edge autobidder is 1 if $m_{e,\sigma}=M$ for at least some $\sigma\in\Sigma$, and at most $(1+\epsilon)/M$ otherwise." This theorem is that statement for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7), with robust input conditions. It is the revenue accounting behind the bounds (7) and (8).
--
--   Consider an instance containing the edge gadget of Tables 4 and 5:
--
--   1. an edge autobidder $E$ values the edge item $e$ at $1+\epsilon$;
--   2. the autobidders $c_\sigma$ ($\sigma\in\Sigma$) value $e$ at $1/M$;
--   3. every other autobidder values $e$ at $0$.
--
--   Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium with $\beta(1+\epsilon)<\epsilon$, and let $p_e$ be the price of $e$ for $E$, i.e. the highest competing bid. Then the payment of $E$ for the edge item satisfies:
--
--   1. $x_{E,e}\,p_e\le1$;
--   2. if $m_{c_\sigma}\ge(1-\beta)M$ for some $\sigma$, then $x_{E,e}\,p_e\ge1-\beta$;
--   3. if $m_{c_\sigma}\le1+\delta$ for all $\sigma$ (where $\delta\ge0$), then $x_{E,e}\,p_e\le\dfrac{1+\delta}{M}$.
--
--   So the edge item yields revenue about $1$ exactly when the edge constraint is satisfied by some label, and revenue $O(1/M)$ otherwise. The inputs $m_{c_\sigma}$ are typically outputs of the [robust AND gadget](p2m:theorem/b64fe854-4f0a-52b4-91d5-056d331f30eb). By [the edge-item lemma](p2m:theorem/4c479096-552f-51c0-aa39-edd65b0b29d7), $E$ wins the whole edge item.
--
--   **Formalization Note** The edge gadget is the structure `EdgeGadget`, and $p_e$ is `I.highestOther m edgeB edgeItem`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Table 4 and the edge-autobidder paragraph (p. 14: 'The price paid by the edge autobidder is 1 if m_{e,sigma} = M for at least some sigma, and at most (1+eps)/M otherwise'), revenue bounds (7)-(8); Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Revenue of the edge item under approximate equilibria** (arXiv:2602.09110v1, Table 4 and
the edge-autobidder paragraph, p. 14: "The price paid by the edge autobidder is 1 if
`m_{e,σ} = M` for at least some `σ ∈ Σ`, and at most `(1+ε)/M` otherwise"; Definition 2.5 and
Remark 2.7). In an instance containing the edge gadget, let `(m, x)` be a `β`-approximate
autobidding equilibrium with `β(1 + ε) < ε`. Then the payment of the edge autobidder for the edge
item, `x_{E,e} p_e`, is at most `1`; it is at least `1 − β` if some `m_{e,σ} ≥ (1 − β) M`; and it is
at most `(1 + δ)/M` if every `m_{e,σ} ≤ 1 + δ` (with `δ ≥ 0`). -/
theorem edge_price_approx {N S L : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε β δ : ℝ)
    (edgeB incB : N) (c : L → N) (edgeItem incItem : S)
    (hG : EdgeGadget I ε edgeB incB c edgeItem incItem) (hε : 0 < ε) (hδ : 0 ≤ δ)
    (hβ : β * (1 + ε) < ε) (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    x edgeB edgeItem * I.highestOther m edgeB edgeItem ≤ 1 ∧
      ((∃ σ, (1 - β) * I.M ≤ m (c σ)) →
        1 - β ≤ x edgeB edgeItem * I.highestOther m edgeB edgeItem) ∧
      ((∀ σ, m (c σ) ≤ 1 + δ) →
        x edgeB edgeItem * I.highestOther m edgeB edgeItem ≤ (1 + δ) / I.M) := by
  sorry

end AutobidInapprox
