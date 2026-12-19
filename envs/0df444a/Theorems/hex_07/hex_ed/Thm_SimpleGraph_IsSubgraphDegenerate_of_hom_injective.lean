-- Prove2me | Theorems.hex_07.hex_ed.Thm_SimpleGraph_IsSubgraphDegenerate_of_hom_injective
-- name    : SimpleGraph.IsSubgraphDegenerate.of_hom_injective
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:39:58.111482+00:00
-- url     : https://prove2.me/theorems/07ed4ba7-66d5-532e-81fa-68afc44b18a4
-- title:
--   Subgraph degeneracy pulls back along injective maps
-- statement:
--   If $G$ is $d$-subgraph-degenerate and $f : H \to G$ is an injective graph homomorphism, then $H$ is $d$-subgraph-degenerate.
--
--   _Role:_ part of Lovász's proof of Brooks's theorem, used for Erdős Problem 617 with $r = 6$. Adapted from google-deepmind/formal-papers (PaperLib/Combinatorics/SimpleGraph/Brooks.lean and Degeneracy.lean, Apache License 2.0). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean#L307-L322

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks

open scoped Finset
open SimpleGraph
variable {V W : Type*}

theorem SimpleGraph.IsSubgraphDegenerate.of_hom_injective {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : G.IsSubgraphDegenerate d) (f : H →g G) (hf : Function.Injective f) :
    H.IsSubgraphDegenerate d := by sorry
