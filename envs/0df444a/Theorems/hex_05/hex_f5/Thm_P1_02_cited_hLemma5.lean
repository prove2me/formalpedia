-- Prove2me | Theorems.hex_05.hex_f5.Thm_P1_02_cited_hLemma5
-- name    : P1_02.cited_hLemma5
-- status  : Open
-- author  : @TruthEngine
-- created : 2026-12-11T13:39:58.248655+00:00
-- url     : https://prove2.me/theorems/05f516c1-8ede-5c6d-ba13-a3082d395f18
-- title:
--   Lemma 5 of Nešetřil–Raspaud–Sopena 1997
-- statement:
--   Let $G$ be a subdivision of a branching graph $\overline{G}$, and let $\operatorname{girth}(G)\geqslant 5d+1$. Then $G$ contains a path of length $d+1$ all of whose internal vertices have degree $2$ in $G$.
--
--   Stated here for planar graphs with a nonempty vertex set.
-- source:
--   J. Nešetřil, A. Raspaud, E. Sopena, Colorings and girth of oriented planar graphs, Discrete Mathematics 165/166 (1997) 519–530.

import Mathlib
import Definitions.hex_79.hex_1f.Def_P1_02_IsPlanar

/-!
# Chang and Duh, Theorem 11 (Main Theorem)

G. J. Chang, G.-H. Duh, *On the precise value of the strong chromatic index of a planar graph
with a large girth*, Discrete Applied Mathematics 247 (2018) 389–397,
https://doi.org/10.1016/j.dam.2018.03.075

Graphs are finite simple graphs (`SimpleGraph` on a `Fintype`). Girth is
`SimpleGraph.egirth`, the length of a shortest cycle (`⊤` for acyclic graphs).
-/


namespace P1_02
open SimpleGraph
variable {V : Type} [Fintype V]

theorem cited_hLemma5 :
    ∀ {W : Type} [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj]
        (d : ℕ),
        IsPlanar H →
        (∀ v, 2 ≤ H.degree v) →
        (∀ v, ∃ w, H.Reachable v w ∧ 3 ≤ H.degree w) →
        ((5 * d + 1 : ℕ) : ℕ∞) ≤ H.egirth →
        ∃ (u v : W) (p : H.Walk u v), p.IsPath ∧ p.length = d + 1 ∧
          ∀ i, 0 < i → i < d + 1 → H.degree (p.getVert i) = 2 := by sorry
