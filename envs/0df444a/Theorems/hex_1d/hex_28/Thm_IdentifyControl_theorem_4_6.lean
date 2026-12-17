-- Prove2me | Theorems.hex_1d.hex_28.Thm_IdentifyControl_theorem_4_6
-- name    : IdentifyControl.theorem_4_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:55:12.76857+00:00
-- url     : https://prove2.me/theorems/1d287f82-f703-5fd3-8a5b-7232acc4f6fd
-- title:
--   Theorem 4.6 — in a DAG a minimum identifying set for flows has size at most $|S|(|S|+1)/2$, tightly
-- statement:
--   Let $G=(V,E)$ be a DAG and $s,t\in V$; let $S$ be a minimum-size identifying set for $X^{\mathrm{path}}_{G,s,t}$ and $S'$ a minimum-size identifying set for $X^{\mathrm{flow}}_{G,s,t}$. Then $|S'|\le(|S|+1)|S|/2$. Moreover, for every $k\in\mathbb N$ there is an instance (a DAG with nodes $s,t$) whose minimum identifying sets for paths have size $k$ and for flows size $k(k+1)/2$, so the bound holds with equality.
--
--   Differences from the source:
--   - encoding: a digraph G = (V, E) → finite types V, E with tail and head maps (parallel arcs, antiparallel arcs and loops allowed); paths are simple and identified with their arc sets; reason: the paper's proofs use parallel arcs (Theorem 4.10) and simple paths; same instances
--   - reading: for every k ∈ ℕ → for every k : ℕ, including k = 0; reason: ℕ is ambiguous about 0; the paper's construction with k = 0 (a single arc from s to t) gives equality 0 = 0
--   - reading: X^flow_{G,s,t}, the s-t-flows of value 1 with balance b_v = −1 at s, 1 at t (s = t not excluded) → the balance vector is b = χ_t − χ_s, which for s = t is 0, so X^flow is then the set of nonnegative circulations; reason: the printed balance formula is contradictory at s = t; this reading keeps the statement true there (the paper's proof applies verbatim) and agrees with the source for every s ≠ t
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Theorem 4.6, p. 12 (PDF 13)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph

set_option autoImplicit false

namespace IdentifyControl

/-- **Theorem 4.6** (Klimm and Matuschke, arXiv:2602.16311v1, Theorem 4.6, p. 12 (PDF 13)). Let
`G = (V, E)` be a DAG and `s, t ∈ V`. Let `S` be a minimum-size identifying set for
`X^path_{G,s,t}` and `S'` a minimum-size identifying set for `X^flow_{G,s,t}`. Then
`|S'| ≤ (|S| + 1)|S| / 2`. Moreover, for every `k ∈ ℕ` there is an instance where `|S| = k` and the
bound holds with equality.

**Formalization Note** The bound is written `2|S'| ≤ (|S| + 1)|S|` in `ℕ`. The tightness part
gives, for every `k`, a DAG on `Fin n` with arcs `Fin m` and nodes `s, t` whose minimum identifying
sets for paths have size `k` and for flows size `k(k + 1)/2`; `k = 0` is included (the paper's
construction with `k = 0` is the single arc `(s, t)`). In the paper's construction the printed
`t = v_{k+1}` is a typo for `t = v_{2k+1}` (Fig. 2, p. 13 (PDF 14)); only the existence claim is
stated. -/
theorem theorem_4_6 :
    (∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
        (G : Digraph V E), G.IsDAG → ∀ (s t : V) (S S' : Finset E),
        IsMinIdentifying (G.Xpath s t) S → IsMinIdentifying (G.Xflow s t) S' →
          2 * S'.card ≤ (S.card + 1) * S.card) ∧
    ∀ k : ℕ, ∃ (n m : ℕ) (G : Digraph (Fin n) (Fin m)) (s t : Fin n) (S S' : Finset (Fin m)),
      G.IsDAG ∧ IsMinIdentifying (G.Xpath s t) S ∧ IsMinIdentifying (G.Xflow s t) S' ∧
        S.card = k ∧ 2 * S'.card = (S.card + 1) * S.card := by sorry

end IdentifyControl
