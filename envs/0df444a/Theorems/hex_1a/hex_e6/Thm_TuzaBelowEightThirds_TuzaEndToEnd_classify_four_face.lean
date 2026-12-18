-- Prove2me | Theorems.hex_1a.hex_e6.Thm_TuzaBelowEightThirds_TuzaEndToEnd_classify_four_face
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.classify_four_face
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:42.405529+00:00
-- url     : https://prove2.me/theorems/1ae6c30d-d782-593d-8f1b-7d857de00c67
-- title:
--   Isomorphism classification of a four-face triangle chain into three cases
-- statement:
--   Let $T_1, T_2, T_3, T_4 \subseteq V$ be four 3-element vertex sets such that consecutive pairs $(T_1, T_2)$, $(T_2, T_3)$, and $(T_3, T_4)$ are distinct and share an edge, while all nonconsecutive pairs $(T_1, T_3)$, $(T_1, T_4)$, and $(T_2, T_4)$ are edge-disjoint. Then the quadruple $(T_1, T_2, T_3, T_4)$ realizes one of the three isomorphism classes of `FourFaceCase`: up to choosing pairwise distinct vertices $v, w, c, d, x$ (and $z \notin \{v, w, c, d, x\}$ in Cases 1 and 3),
--
--   $$
--   T_2 = \{v, w, c\},\quad T_3 = \{v, w, d\},\quad T_1 = \{v, c, x\},\quad T_4 \in \bigl\{\{w, d, z\},\; \{w, d, x\},\; \{v, d, z\}\bigr\}.
--   $$
--
--   These three branches correspond respectively to Case 1 ($T_4 = \{w, d, z\}$, $x \ne z$), Case 2 ($T_4 = \{w, d, x\}$), and Case 3 ($T_4 = \{v, d, z\}$, $x \ne z$). This classification organizes the per-domain cover and 2-colorability analysis of touched positions in the regional bound.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix A (TuzaAppendixA.lean)

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.classify_four_face {T₁ T₂ T₃ T₄ : Finset V}
    (h1c : T₁.card = 3) (h2c : T₂.card = 3) (h3c : T₃.card = 3) (h4c : T₄.card = 3)
    (hm12 : ¬ Disjoint (triEdges T₁) (triEdges T₂))
    (hm23 : ¬ Disjoint (triEdges T₂) (triEdges T₃))
    (hm34 : ¬ Disjoint (triEdges T₃) (triEdges T₄))
    (hd13 : Disjoint (triEdges T₁) (triEdges T₃))
    (hd14 : Disjoint (triEdges T₁) (triEdges T₄))
    (hd24 : Disjoint (triEdges T₂) (triEdges T₄))
    (hne12 : T₁ ≠ T₂) (hne23 : T₂ ≠ T₃) (hne34 : T₃ ≠ T₄) :
    Nonempty (FourFaceCase V T₁ T₂ T₃ T₄) := by sorry
