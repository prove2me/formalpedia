-- Prove2me | Theorems.hex_38.hex_bb.Thm_TuzaBelowEightThirds_TuzaEndToEnd_card_E_page_le
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.card_E_page_le
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:51:44.347322+00:00
-- url     : https://prove2.me/theorems/38bb3b80-6863-50b0-87c3-7eff3b1453f8
-- title:
--   Cardinality upper bound for the explicit page cover E_page
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, singleton-group sources $Q_L = Q_L(\mathrm{lt})$, repeated sources $Q_{\ge 2} = \mathrm{repeatedSources}(\mathrm{lt})$, private singleton sources $Q_L^{\mathrm{priv}} = \mathrm{Q\_L\_priv}(\mathrm{lt})$, and private hinge set $H_L = H_L(\mathrm{lt})$. Then the explicit page cover edge set $E_{\mathrm{page}} = E_0 \cup \bigcup_{q \in Q_0 \cup Q_{\mathrm{rep}}} \mathrm{gates}(q)$ satisfies
--
--   $$
--   |E_{\mathrm{page}}| + |Q_L| + |Q_{\ge 2}| + |Q_L^{\mathrm{priv}}| \le 3\bigl(|A| + |P|\bigr) + |H_L|.
--   $$
--
--   Combined with the triangle-cover verification `isTriangleCover_E_page`, this yields the second page-cover inequality of Proposition B.3.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix B (TuzaAppendixB.lean)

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.card_E_page_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    (E_page lt).card + (Q_L lt).card + (repeatedSources lt).card + (Q_L_priv lt).card ≤
      3 * (lt.A.card + lt.P.card) + (H_L lt).card := by sorry
