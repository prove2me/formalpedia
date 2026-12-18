-- Prove2me | Theorems.hex_08.hex_e4.Thm_TuzaBelowEightThirds_TuzaEndToEnd_markCount_le_three
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.markCount_le_three
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:54:41.126934+00:00
-- url     : https://prove2.me/theorems/08e4d275-170b-5f72-923f-fea40c7918ed
-- title:
--   Every Packing Triangle Owns at Most Three Marks
-- statement:
--   Let $(\mathcal{N}, \mathcal{M}, \mathcal{U})$ be a marked triangle packing in a simple graph $G_0$, and let $T \in \mathcal{N}$ be any triangle of the packing. Denote by $\mathcal{M}_T = \{\sigma \in \mathcal{M} : E(\sigma) \cap E(T) \ne \varnothing\}$ and $\mathcal{U}_T = \{u \in \mathcal{U} : E(u) \cap E(T) \ne \varnothing\}$ the sets of triangle marks and tetrahedral marks owned by $T$. Then
--
--   $$
--   |\mathcal{M}_T| + |\mathcal{U}_T| \le 3.
--   $$
--
--   This bound ensures that removing a single multiply marked packing triangle $T$ in Step 1 of Lemma C.2 discards at most $3$ owned marks.
-- source:
--   A Uniform Improvement on the Triangle Packing to Covering Ratio Below 8/3 (2026), Appendix C, Lemma C.2 (Step 1) (TuzaAppendixC.lean)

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V] {G₀ : SimpleGraph V}

theorem TuzaBelowEightThirds.TuzaEndToEnd.markCount_le_three (mp : MarkedPacking G₀) {T : Finset V} (hTN : T ∈ mp.N) :
    markCount mp T ≤ 3 := by sorry
