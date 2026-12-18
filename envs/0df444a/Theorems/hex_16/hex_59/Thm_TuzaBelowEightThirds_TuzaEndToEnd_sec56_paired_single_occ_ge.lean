-- Prove2me | Theorems.hex_16.hex_59.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_paired_single_occ_ge
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.sec56_paired_single_occ_ge
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:19.615405+00:00
-- url     : https://prove2.me/theorems/1659f541-f31d-5712-97a6-72174eff5e06
-- title:
--   Lower Bound on Singly Occupied Paired Roots
-- statement:
--   Let $(O, A, P)$ be a lexicographically optimal three-packing of a simple graph $G = (V, E)$ with $K = A \cup P$, and let $c_1^P$ count the paired roots $R \in \mathrm{pairedRoots}(O, A)$ satisfying $|E(R) \cap E(K)| = 1$. Then
--
--   $$
--   |A| - u - 2(|P| - |Q|) \le c_1^P,
--   $$
--
--   where $u = |\mathrm{touchedPairedRoots}(O, A, Q)|$ is the number of paired roots met by $Q$. This inequality supplies both the upper bound on singly occupied unpaired roots $c_1^U = c_1 - c_1^P$ in Section 5 and the supply of paired-root triangle marks in Section 6.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Section 5, Lemma 5.1, and Section 6, Lemma 6.2 (TuzaSection56.lean)

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.sec56_paired_single_occ_ge {G : SimpleGraph V} (lt : LexTriple G) :
    let c1P := (pairedRoots lt.O lt.A).filter (fun R => (triEdges R ∩ packEdges lt.K).card = 1)
    (lt.A.card : ℤ) - (touchedPairedRoots lt.O lt.A lt.Q).card -
      2 * ((lt.P.card : ℤ) - lt.Q.card) ≤ c1P.card := by sorry
