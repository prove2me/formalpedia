-- Prove2me | Theorems.hex_31.hex_0d.Thm_TuzaStrongInduction_thm08_single_ruiner_6vertex_exact_counts
-- name    : TuzaStrongInduction.thm08_single_ruiner_6vertex_exact_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:15:44.594986+00:00
-- url     : https://prove2.me/theorems/310d9db0-3553-56e2-93fb-9a364eb20f71
-- title:
--   Single-Ruiner 6-Vertex Active Book Exact Counts ($15/32 + 12/32 = 27/32$)
-- statement:
--   Consider a 6-vertex active book with spine vertex $v$, opposite endpoints $x, y$, and a single ruiner pair $(u_j, v_j)$, under a uniform independent 2-coloring of all five vertices ($2^5 = 32$ states).
--
--   Let `countBool5 ruined1SpineAdded` and `countBool5 ruined1OppAdded` denote the numbers of states adding the spine edge and the opposite edge, respectively. Then
--
--   $$\mathrm{countBool5}(\mathrm{ruined1SpineAdded}) = 15, \quad \mathrm{countBool5}(\mathrm{ruined1OppAdded}) = 12, \quad 15 + 12 = 27.$$
--
--   This proves that a single ruiner raises the expected extra cost from $3/4 = 24/32$ to $27/32 = 3/4 + 3/32$, reducing the ruiner penalty per book from $1/8 = 4/32$ to $3/32$.
--
--   **Formalization Note** Exhaustive finite-domain verification over `Bool^5` from `ARR-2026-44H4743DA58AGA2Q` (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L173-L177

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm08_single_ruiner_6vertex_exact_counts :
    countBool5 ruined1SpineAdded = 15 ∧
    countBool5 ruined1OppAdded = 12 ∧
    countBool5 ruined1SpineAdded + countBool5 ruined1OppAdded = 27 := by sorry
