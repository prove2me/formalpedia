-- Prove2me | Theorems.hex_31.hex_2b.Thm_TuzaBelowEightThirds_TuzaEndToEnd_fourFace_case3_two_packings
-- name    : TuzaBelowEightThirds.TuzaEndToEnd.fourFace_case3_two_packings
-- status  : Proved
-- author  : @geoboy
-- created : 2026-12-17T20:53:48.54218+00:00
-- url     : https://prove2.me/theorems/312bd79a-c79d-5197-92cd-613d6f4e1713
-- title:
--   Two 3-triangle local packings for a saturated Case 3 four-face domain
-- statement:
--   Let $G = (V, E)$ be a simple graph containing four triangles $T_1 = \{v, c, x\}$, $T_2 = \{v, w, c\}$, $T_3 = \{v, w, d\}$, and $T_4 = \{v, d, z\}$ on six pairwise distinct vertices $v, w, c, d, x, z \in V$ (a Case 3 four-face domain), and let $E_{\mathrm{dom}} = E(T_1) \cup E(T_2) \cup E(T_3) \cup E(T_4)$. If all three extra edges $xw, wz, xz$ belong to $E(G)$, then $G$ admits two 3-triangle packings $P_1$ and $P_2$ satisfying
--
--   $$
--   |P_1| = 3,\; E(P_1) \subseteq E_{\mathrm{dom}} \cup \{xz, wz\}, \qquad |P_2| = 3,\; E(P_2) \subseteq E_{\mathrm{dom}} \cup \{xz, xw\}.
--   $$
--
--   Since a four-face domain has quota $2$, these two size-3 packings force each extra pair $\{xz, wz\}$ and $\{xz, xw\}$ to hit every option of another domain, deriving a contradiction whenever all three extra edges exist outside $S_0$.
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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem TuzaBelowEightThirds.TuzaEndToEnd.fourFace_case3_two_packings {G : SimpleGraph V}
    {T₁ T₂ T₃ T₄ : Finset V} {v w c d x z : V}
    (hvw : v ≠ w) (hvc : v ≠ c) (hvd : v ≠ d) (hvx : v ≠ x) (hvz : v ≠ z)
    (hwc : w ≠ c) (hwd : w ≠ d) (hwx : w ≠ x) (hwz : w ≠ z)
    (hcd : c ≠ d) (hcx : c ≠ x) (hcz : c ≠ z)
    (hdx : d ≠ x) (hdz : d ≠ z) (hxz : x ≠ z)
    (hT₁ : T₁ = {v, c, x}) (hT₂ : T₂ = {v, w, c})
    (hT₃ : T₃ = {v, w, d}) (hT₄ : T₄ = {v, d, z})
    (hT1G : G.IsNClique 3 T₁) (hT2G : G.IsNClique 3 T₂)
    (hT3G : G.IsNClique 3 T₃) (hT4G : G.IsNClique 3 T₄)
    (hxwG : s(x, w) ∈ G.edgeSet) (hwzG : s(w, z) ∈ G.edgeSet) (hxzG : s(x, z) ∈ G.edgeSet) :
    (∃ P₁ : Finset (Finset V), IsTrianglePacking G P₁ ∧ P₁.card = 3 ∧
      packEdges P₁ ⊆
        (triEdges T₁ ∪ triEdges T₂ ∪ triEdges T₃ ∪ triEdges T₄) ∪ {s(x, z), s(w, z)}) ∧
    (∃ P₂ : Finset (Finset V), IsTrianglePacking G P₂ ∧ P₂.card = 3 ∧
      packEdges P₂ ⊆
        (triEdges T₁ ∪ triEdges T₂ ∪ triEdges T₃ ∪ triEdges T₄) ∪ {s(x, z), s(x, w)}) := by sorry
