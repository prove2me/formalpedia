-- Prove2me | Theorems.hex_02.hex_40.Thm_ssc_ham_boundary_search_size
-- name    : ssc_ham_boundary_search_size
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:10.033983+00:00
-- url     : https://prove2.me/theorems/0240940e-046e-56d4-9ea5-d9de6dc488d3
-- title:
--   Number of boundary-color and competitor pairs
-- statement:
--   For a queried set of j out of m edges, there are at most (2j)^(2j) binom(m,j) pairs of colorings of the active vertices and candidate edge sets of the queried size.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, membership in the minimum boundary family, p. 12

import Definitions.hex_31.hex_0d.Def_SscHamDecision

open Ssc Ssc.HamCuts

theorem ssc_ham_boundary_search_size {m n : ℕ} (src dst : Fin m → Fin n) (S : Finset (Fin m)) :
    let U := terminals src dst S
    let c := ((Finset.univ : Finset (Fin m)).powersetCard S.card).card
    Fintype.card (U→U) * c ≤ (2*S.card)^(2*S.card) * m.choose S.card := by sorry
