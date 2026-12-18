-- Prove2me | Theorems.hex_31.hex_e0.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_gate_partners
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_gate_partners
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:40.382668+00:00
-- url     : https://prove2.me/theorems/31e0fc81-6356-59ac-bf0c-03b2187448bd
-- title:
--   Rule-Count Bound for Conditional Gate-Partner Selection Rules
-- statement:
--   Let $V$ be a finite vertex type with decidable equality, let $e \in \mathrm{Sym}^2(V)$ be a target edge, let $w, u \in V$ satisfy $w \neq u$, and let $S \subseteq V$ be a finset of partner heads with $w \notin S$ and $u \notin S$. The two-coloring rule selecting $e$ whenever $c(w) \neq c(u)$ and at least one partner edge $wv$ ($v \in S$) crosses satisfies
--
--   $$8 \cdot \mathrm{ruleCount}\bigl(\langle e, c \mapsto \mathrm{decide}(c(w) \neq c(u) \wedge \exists v \in S,\ c(w) \neq c(v))\rangle\bigr) \le w(|S|) \cdot 2^{|V|},$$
--
--   where $w(0) = 0$, $w(1) = 2$, $w(2) = 3$, and $w(d) = 4$ for $d \ge 3$.
--
--   This wrapper packages `gate_partners_weight` directly in the `ColorRule` / `ruleCount` API consumed when summing contact-rule weights in Section 3.2.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2 (Proposition 3.5) / TuzaCore.lean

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

theorem TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_gate_partners {V : Type*} [Fintype V] [DecidableEq V]
    (e : Sym2 V) {w u : V} {S : Finset V} (hwS : w ∉ S) (huS : u ∉ S) (hwu : w ≠ u) :
    8 * ruleCount ⟨e, fun c => decide (c w ≠ c u ∧ ∃ v ∈ S, c w ≠ c v)⟩ ≤
      (if S.card = 0 then 0 else if S.card = 1 then 2 else if S.card = 2 then 3 else 4) *
        2 ^ Fintype.card V := by sorry
