-- Prove2me | Theorems.hex_43.hex_67.Thm_TuzaBelowEightThirds_TuzaEndToEnd_ruleCount_two_incident_cross
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_two_incident_cross
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:57:21.913775+00:00
-- url     : https://prove2.me/theorems/4367c37b-89ce-5df5-9459-c7a8d2c66cfd
-- title:
--   Exact Weight 2 for a Two-Incident-Crossing Edge Rule
-- statement:
--   Let $V$ be a finite vertex type with decidable equality, let $e \in \mathrm{Sym}^2(V)$ be any target edge, and let $w, u, v \in V$ be three pairwise distinct vertices. The two-coloring rule selecting $e$ whenever both incident edges $wu$ and $wv$ cross has exact scaled firing count
--
--   $$8 \cdot \mathrm{ruleCount}\bigl(\langle e, c \mapsto \mathrm{isCross}(c, wu) \wedge \mathrm{isCross}(c, wv)\rangle\bigr) = 2 \cdot 2^{|V|}.$$
--
--   This calculation prices individual set-aside boundary triangle rules and single-partner ($\gamma = 1$) gate-contact rules at exact scaled weight $2$.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 3.2 and Appendix A.2 / TuzaCore.lean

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

theorem TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_two_incident_cross {V : Type*} [Fintype V] [DecidableEq V]
    (e : Sym2 V) {w u v : V} (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v) :
    8 * ruleCount ⟨e, fun c => isCross c s(w, u) && isCross c s(w, v)⟩ =
      2 * 2 ^ Fintype.card V := by sorry
