-- Prove2me | Theorems.hex_24.hex_c0.Thm_TuzaBelowEightThirds_TuzaEndToEnd_exists_konig_boundary_cover
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.exists_konig_boundary_cover
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:53:41.396677+00:00
-- url     : https://prove2.me/theorems/24c0929f-d0ac-571f-b9b1-bd7c0dfe907d
-- title:
--   Maximum matching and filtered minimum vertex cover for the auxiliary boundary bipartite graph
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, and let $\mathrm{Rel} = \mathrm{auxBipRel}(G, O, A, P)$ be the auxiliary bipartite relation joining an untouched paired root $R$ to an outside-$E_{\mathrm{init}}$ red edge $\rho$ whenever some non-link boundary triangle at $R$ contains $\rho$. Then there exist a maximum matching $M$ and a vertex cover $(C_L, C_R)$ of $\mathrm{Rel}$ such that
--
--   $$
--   |C_L| + |C_R| = |M|, \qquad C_L \subseteq \mathrm{untouchedPairedRoots}(O, A, Q), \qquad \forall\, \rho \in C_R,\; \rho \in E(G) \setminus E_{\mathrm{init}}(G, O, A, Q).
--   $$
--
--   This couples the matching size $\mu = |M|$ entering the strengthened regional cover bound with a matching-size family of valid left and right boundary rules of total weight $4\mu$.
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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.exists_konig_boundary_cover [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) :
    ∃ (M : Finset (Finset V × Sym2 V)) (CL : Finset (Finset V)) (CR : Finset (Sym2 V)),
      IsBipMatching (auxBipRel G lt.O lt.A lt.P) M ∧
      (∀ M', IsBipMatching (auxBipRel G lt.O lt.A lt.P) M' → M'.card ≤ M.card) ∧
      IsBipCover (auxBipRel G lt.O lt.A lt.P) CL CR ∧
      CL.card + CR.card = M.card ∧
      CL ⊆ untouchedPairedRoots lt.O lt.A (Q lt.O lt.P) ∧
      (∀ rho ∈ CR, rho ∈ G.edgeFinset ∧ rho ∉ E_init G lt.O lt.A (Q lt.O lt.P)) := by sorry
