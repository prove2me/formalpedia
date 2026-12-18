-- Prove2me | Theorems.hex_34.hex_80.Thm_TuzaBelowEightThirds_TuzaEndToEnd_pow_mul_card_filter_local
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.pow_mul_card_filter_local
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:55:52.077486+00:00
-- url     : https://prove2.me/theorems/3480bce8-66a2-5f22-8b25-9955083c2181
-- title:
--   Master Local-Event Counting Identity on Vertex Two-Colorings
-- statement:
--   Let $V$ be a finite vertex type with decidable equality, let $k \in \mathbb{N}$, let $f : \mathrm{Fin}\,k \hookrightarrow V$ be an injective embedding selecting $k$ distinct vertices of $V$, and let $\mathrm{pred} : (\mathrm{Fin}\,k \to \mathrm{Bool}) \to \mathrm{Prop}$ be any decidable local predicate on $k$-bit patterns. Then the number of global vertex two-colorings $c : V \to \mathrm{Bool}$ whose restriction $c \circ f$ satisfies $\mathrm{pred}$ obeys
--
--   $$2^k \cdot \bigl|\{c : V \to \mathrm{Bool} \mid \mathrm{pred}(c \circ f)\}\bigr| = \bigl|\{g : \mathrm{Fin}\,k \to \mathrm{Bool} \mid \mathrm{pred}(g)\}\bigr| \cdot 2^{|V|}.$$
--
--   This master counting identity powers every exact two-coloring rule weight calculation in the formalization, reducing arbitrary global firing counts on $V \to \mathrm{Bool}$ to exact truth-table counts on $2$, $3$, or $4$ bits.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2 / TuzaCore.lean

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem TuzaBelowEightThirds.TuzaEndToEnd.pow_mul_card_filter_local {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (f : Fin k ↪ V) (pred : (Fin k → Bool) → Prop) [DecidablePred pred] :
    2 ^ k * (Finset.univ.filter (fun c : V → Bool => pred (fun i => c (f i)))).card =
      (Finset.univ.filter pred).card * 2 ^ Fintype.card V := by sorry
