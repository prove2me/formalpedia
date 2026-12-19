-- Prove2me | Theorems.hex_12.hex_27.Thm_AutobidInapprox_wcsp_restrict_seq
-- name    : AutobidInapprox.wcsp_restrict_seq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:07:35.486942+00:00
-- url     : https://prove2.me/theorems/1227f5a0-4dbc-5039-9a98-1553b1781f53
-- title:
--   Theorem 4.9 reduction: the label part of any sequence is a label-gadget sequence
-- statement:
--   This lemma isolates the label assignment part of a sequence of the Theorem 4.9 welfare reduction instance. The proof of Theorem 4.9 uses it implicitly when it applies the soundness of the label gadgets inside the reduction.
--
--   Consider the welfare reduction instance for a label CSP with variables $z_1,\dots,z_d$, a nonempty label set $\Sigma$ and clauses $\mathcal C$. It has label autobidders $(i,\sigma)$ with gadget items $(i,j)$ (the label assignment gadgets scaled by $\eta$). For every clause $C$ it also has a clause autobidder $C$ and an incumbent clause autobidder $J_C$, with a clause item (valued $1+\epsilon$ by $C$ and $1/M$ by its active labels) and an incumbent clause item (valued $(1+\epsilon)/M$ by $C$ and $1$ by $J_C$), as in Table 5. Let $\eta>0$, $K>0$, $\epsilon>0$ and $M\ge1$.
--
--   Let $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})_{t=1}^T$ be any second-price sequence of this instance that satisfies the $\beta$-approximate time-average RoS constraints (Definition 4.1). Then for every round $t\in[T]$:
--
--   1. no clause or incumbent clause autobidder receives any part of a gadget item;
--   2. no label autobidder receives any part of a clause item or an incumbent clause item;
--   3. the restriction $\bigl(m^{(t)}_{(i,\sigma)},\,x^{(t)}_{(i,\sigma),(i',j)}\bigr)$ to the label autobidders and gadget items is a second-price sequence of the $d$ label assignment gadgets side by side that satisfies the same $\beta$-approximate time-average RoS constraints.
--
--   The reason is that every gadget item is valued positively by some label, while clause-block autobidders bid $0$ on it. Conversely, a clause autobidder bids at least $1+\epsilon$ on its clause item, while the active labels bid at most $M\cdot\frac1M=1$ there. On the incumbent clause item the incumbent bids at least $1$, while labels bid $0$. So the two parts of the instance only interact through the clause items' prices.
--
--   This lets the soundness analysis of the label gadgets (Lemma 4.3, Corollary 4.4) be applied verbatim inside the reduction.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 4.2 (p. 22), proof of Theorem 4.9 (pp. 34-36; label-gadget soundness used inside the reduction), Table 5 (p. 16), Definition 4.1 (pp. 18-19)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The label part of a Theorem 4.9 sequence** (arXiv:2602.09110v1, Section 4.2 and the proof of
Theorem 4.9, p. 36, where the soundness of the label gadgets, Lemma 4.3 / Corollary 4.4, is used
inside the welfare reduction). Let `η, K, ε > 0`, `M ≥ 1` and `L` nonempty. In every second-price
sequence of `wcspInstance` satisfying the `β`-approximate time-average RoS constraints:
* no clause or incumbent clause autobidder ever receives a gadget item, and no label autobidder
  ever receives a clause item or an incumbent clause item;
* restricting multipliers and allocations to the label autobidders and the gadget items gives a
  second-price sequence of `labelGadgets d L η M K` satisfying the same constraints. -/
theorem wcsp_restrict_seq (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε β : ℝ) (hη : 0 < η) (hK : 0 < K) (hM : 1 ≤ M)
    (hε : 0 < ε) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hseq : (wcspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x) :
    (∀ t ∈ Finset.Icc 1 T, ∀ b q, x t (Sum.inr b) (Sum.inl q) = 0) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ p b, x t (Sum.inl p) (Sum.inr b) = 0) ∧
    (labelGadgets d L η M K).IsSecondPriceSeq T β (fun t p => m t (Sum.inl p))
      (fun t p q => x t (Sum.inl p) (Sum.inl q)) := by
  sorry

end AutobidInapprox
