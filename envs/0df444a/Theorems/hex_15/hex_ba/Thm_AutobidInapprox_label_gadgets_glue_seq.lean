-- Prove2me | Theorems.hex_15.hex_ba.Thm_AutobidInapprox_label_gadgets_glue_seq
-- name    : AutobidInapprox.label_gadgets_glue_seq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:22:27.087866+00:00
-- url     : https://prove2.me/theorems/15ba3dce-4c80-52d8-a94f-0f6f7e732ff7
-- title:
--   Gluing label-gadget sequences: $d$ independent copies give a sequence of $G^d$
-- statement:
--   This is the gluing principle for the label assignment gadgets of Section 4.1, the setting of Corollary 4.4.
--
--   Let $\Sigma$ be a finite set of labels, $\eta \ge 0$, $K \ge 0$, $M \ge 1$, $\beta \in \mathbb R$ and $T \ge 1$. The label assignment gadget $G(\Sigma,\eta,M,K)$ has one autobidder per label $\sigma\in\Sigma$ and one item per label plus a shared item $\star$. Autobidder $\sigma$ values the shared item $\eta K$, its own item $\eta M$, and every other label item $\eta$. The instance $G^d$ places $d$ copies side by side: autobidder $(i,\sigma)$ values item $(i,j)$ as autobidder $\sigma$ values $j$ in $G$, and values every item of another copy $i'\neq i$ at $0$.
--
--   For every $i\in[d]$, let $\bigl(m_i^{(t)}, x_i^{(t)}\bigr)_{t=1}^T$ be a second-price sequence of $G$ that satisfies the $\beta$-approximate time-average RoS constraints (Definition 4.1). Define the glued sequence of $G^d$ by
--
--   $$
--   m^{(t)}_{(i,\sigma)} = m_i^{(t)}(\sigma), \qquad
--   x^{(t)}_{(i,\sigma),(i',j)} = \begin{cases} x_i^{(t)}(\sigma, j) & \text{if } i' = i,\\ 0 & \text{if } i' \neq i. \end{cases}
--   $$
--
--   Then $\bigl(m^{(t)}, x^{(t)}\bigr)_{t=1}^T$ is a second-price sequence of $G^d$ satisfying the $\beta$-approximate time-average RoS constraints.
--
--   The gadgets do not interact: each copy's items receive bids of $0$ from the other copies. So the highest competing bid on item $(i,j)$ is the same as in copy $i$ alone, and every constraint of Definition 4.1 for autobidder $(i,\sigma)$ is the corresponding constraint for $\sigma$ in copy $i$. This lets per-gadget examples, such as the two-phase sequences showing that Lemma 4.3 is tight, be combined into examples for the multi-gadget statement of Corollary 4.4.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 4.1 (p. 19, label assignment gadgets side by side), Definition 4.1 (pp. 18-19), Corollary 4.4 (p. 20)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- Gluing `d` label-gadget sequences side by side (Section 4.1, the setting of Corollary 4.4): if
for every `i ∈ [d]` the pair `(m_i, x_i)` is a second-price sequence of one label assignment gadget
satisfying the `β`-approximate time-average RoS constraints, then running them in parallel —
autobidder `(i, σ)` uses multiplier `m_i^{(t)}(σ)` and receives `x_i^{(t)}(σ, j)` of item `(i, j)` and
nothing of the other gadgets' items — is such a sequence of `labelGadgets d L η M K`. -/
theorem label_gadgets_glue_seq (d : ℕ) (L : Type) [Fintype L] (η M K β : ℝ) (hη : 0 ≤ η)
    (hK : 0 ≤ K) (hM : 1 ≤ M) (T : ℕ) (hT : 1 ≤ T)
    (m : Fin d → ℕ → L → ℝ) (x : Fin d → ℕ → L → Option L → ℝ)
    (hseq : ∀ i, (labelGadget L η M K).IsSecondPriceSeq T β (m i) (x i)) :
    (labelGadgets d L η M K).IsSecondPriceSeq T β (fun t p => m p.1 t p.2)
      (fun t p q => if p.1 = q.1 then x p.1 t p.2 q.2 else 0) := by
  sorry

end AutobidInapprox
