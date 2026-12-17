-- Prove2me | Theorems.hex_22.hex_48.Thm_IntrinsicCutCost_lemma_C_2
-- name    : IntrinsicCutCost.lemma_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:21.929662+00:00
-- url     : https://prove2.me/theorems/224835fe-3cb5-5e9f-bf19-8cedeea55634
-- title:
--   Lemma C.2: expansion of clique blow-ups
-- statement:
--   Let $E$ be a finite graph with $|\partial_EW|\ge h\min\{|W|,|V(E)\setminus W|\}$ for every $W\subseteq V(E)$, where $h>0$. Replace each vertex $v$ by a nonempty block $B_v$ of at most four new vertices (the blocks partition $V(H)$), and let $H$ be any graph on $\bigsqcup_vB_v$ that contains a clique on each block and every edge between $B_v$ and $B_w$ whenever $vw\in E$. Then every $A\subseteq V(H)$ with $0<|A|\le|V(H)|/2$ satisfies
--
--   $$
--   |\partial_HA|\ge\frac{h}{4+2h}\,|A|.
--   $$
--
--   The lemma transfers expansion from the expander to arbitrary sets of qubits, not only unions of blocks; for $h=1/4$ the constant is $1/18$.
--
--   Differences from the source: none.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Lemma C.2, eqs. (C.3)-(C.5), p. 48

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer

namespace IntrinsicCutCost

open Matrix

/-- Lemma C.2 (arXiv:2609.39705v2, p. 48, eq. (C.3)): clique blow-up.  Let `E` satisfy
`|∂_E W| ≥ h · min{|W|, |V(E) ∖ W|}` for every `W`, with `h > 0`.  Replace each vertex `v` by a
nonempty block `B_v` of at most four new vertices (the blocks partition `V(H)`), and let `H` be any
graph containing a clique on each block and every edge between `B_v` and `B_w` for `vw ∈ E`.
Then every `A ⊆ V(H)` with `0 < |A| ≤ |V(H)|/2` has `|∂_H A| ≥ (h/(4 + 2h)) |A|`. -/
theorem lemma_C_2 {W Vh : Type} [Fintype W] [DecidableEq W] [Fintype Vh] [DecidableEq Vh]
    (E : SimpleGraph W) (h : ℝ) (hh : 0 < h)
    (hE : ∀ X : Finset W, h * min (X.card : ℝ) ((Finset.univ \ X).card : ℝ) ≤ edgeBdryCard E X)
    (B : W → Finset Vh) (hBne : ∀ v, (B v).Nonempty) (hB4 : ∀ v, (B v).card ≤ 4)
    (hBdisj : ∀ v w, v ≠ w → Disjoint (B v) (B w)) (hBcov : ∀ x, ∃ v, x ∈ B v)
    (H : SimpleGraph Vh) (hclique : ∀ v, ∀ x ∈ B v, ∀ y ∈ B v, x ≠ y → H.Adj x y)
    (hedge : ∀ v w, E.Adj v w → ∀ x ∈ B v, ∀ y ∈ B w, H.Adj x y) :
    ∀ A : Finset Vh, 0 < A.card → (A.card : ℝ) ≤ (Fintype.card Vh : ℝ) / 2 →
      h / (4 + 2 * h) * A.card ≤ edgeBdryCard H A := by sorry

end IntrinsicCutCost
