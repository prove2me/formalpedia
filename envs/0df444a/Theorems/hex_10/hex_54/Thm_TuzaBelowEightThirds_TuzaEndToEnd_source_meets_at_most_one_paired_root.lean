-- Prove2me | Theorems.hex_10.hex_54.Thm_TuzaBelowEightThirds_TuzaEndToEnd_source_meets_at_most_one_paired_root
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.source_meets_at_most_one_paired_root
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:58:30.763078+00:00
-- url     : https://prove2.me/theorems/10542a14-7d1e-5097-ac4f-047b0042cac9
-- title:
--   Each source in the residual packing meets at most one paired root
-- statement:
--   Let $G = (V, E)$ be a simple graph, let $O$ be a maximum triangle packing in $G$ (so $|O'| \le |O|$ for every triangle packing $O'$ in $G$), let $A$ be a triangle packing in $G$ in which every triangle has exactly one blue edge (an edge in $E(O)$), and let $Q_s$ be a triangle packing in $H = G - E(A)$ in which every triangle has exactly one red edge (an edge outside $E(O)$). Write $\mathrm{pairedRoots}(O, A)$ for the set of roots in $O$ sharing an edge with some triangle of $A$. For any source $q \in Q_s$ and any two paired roots $R_1, R_2 \in \mathrm{pairedRoots}(O, A)$,
--
--   $$
--   \bigl(E(q) \cap E(R_1) \ne \emptyset \;\wedge\; E(q) \cap E(R_2) \ne \emptyset\bigr) \implies R_1 = R_2.
--   $$
--
--   This exclusion establishes both that every link source has a unique unpaired other root (used to build four-face domains in the regional bound) and that the map from links to touched paired roots is well-defined.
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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.source_meets_at_most_one_paired_root {G : SimpleGraph V}
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O)
    (hO_max : ∀ O', IsTrianglePacking G O' → O'.card ≤ O.card)
    (hA : IsTrianglePacking G A)
    (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1)
    {q R₁ R₂ : Finset V} (hq : q ∈ Qs)
    (hR₁ : R₁ ∈ pairedRoots O A) (hR₂ : R₂ ∈ pairedRoots O A)
    (hm1 : ¬ Disjoint (triEdges q) (triEdges R₁))
    (hm2 : ¬ Disjoint (triEdges q) (triEdges R₂)) :
    R₁ = R₂ := by sorry
