-- Prove2me | Theorems.hex_07.hex_3a.Thm_TuzaBelowEightThirds_TuzaEndToEnd_page_common_tail_choice
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.page_common_tail_choice
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:56:19.777497+00:00
-- url     : https://prove2.me/theorems/073a3f34-c1b5-51e2-a8c5-0d51058b20da
-- title:
--   Collision-free apex selection and zero apex loss for a common-tail source pair
-- statement:
--   Let $G = (V, E)$ be a finite simple graph with lexicographically optimal three-packing $\mathrm{lt} = (O, A, P)$, let $J$ be a triangle in $H = G - E(A)$ edge-disjoint from $E_{\mathrm{page}}(\mathrm{lt})$, and let $q_1 \ne q_2 \in \mathrm{pageAvailSources}(\mathrm{lt})$ meet $J$ with orientation witnesses $d_1, d_2$ sharing a common tail $d_1.a = d_2.a$. Then neither source loses any candidate apex to $J$, and there exist available apices yielding edge-disjoint replacement free pages:
--
--   $$
--   X_{q_1}^0 \setminus J = X_{q_1}^0, \qquad X_{q_2}^0 \setminus J = X_{q_2}^0, \qquad \exists\, y_1 \in X_{q_1}^0 \setminus J,\; \exists\, y_2 \in X_{q_2}^0 \setminus J,\; E\bigl(\mathrm{freePageOf}(O, q_1, y_1)\bigr) \cap E\bigl(\mathrm{freePageOf}(O, q_2, y_2)\bigr) = \emptyset.
--   $$
--
--   This resolves every common-tail constraint arising in the 2-source and 3-source cases of the proof that $E_{\mathrm{page}}$ is a triangle cover.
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
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.page_common_tail_choice {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J q₁ q₂ : Finset V}
    (hTH : lt.H.IsNClique 3 J) (hdisj : Disjoint (triEdges J) (E_page lt))
    (hq1A : q₁ ∈ pageAvailSources lt) (hq2A : q₂ ∈ pageAvailSources lt) (hne : q₁ ≠ q₂)
    (d₁ : GateData lt J q₁) (d₂ : GateData lt J q₂) (htail : d₁.a = d₂.a) :
    (candApices lt q₁ \ J = candApices lt q₁) ∧
    (candApices lt q₂ \ J = candApices lt q₂) ∧
    ∃ y₁ ∈ candApices lt q₁ \ J, ∃ y₂ ∈ candApices lt q₂ \ J,
      Disjoint (triEdges (freePageOf lt.O q₁ y₁)) (triEdges (freePageOf lt.O q₂ y₂)) := by sorry
