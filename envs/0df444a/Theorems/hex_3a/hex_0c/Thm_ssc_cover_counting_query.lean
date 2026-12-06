-- Prove2me | Theorems.hex_3a.hex_0c.Thm_ssc_cover_counting_query
-- name    : ssc_cover_counting_query
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:30.790473+00:00
-- url     : https://prove2.me/theorems/3a0c9c1a-135f-51ca-a37b-9cda6c55f6c4
-- title:
--   A depth-first inclusion–exclusion count detects exact-size completions
-- statement:
--   A signed subset fold on the uncovered elements is positive exactly when some r distinct allowed input sets cover all those elements.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.4, canonical membership and counting queries, p. 8

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle

theorem ssc_cover_counting_query {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n)) (J : Finset (Fin m)) (r : ℕ) :
    0 < Ssc.CoverOracle.count sets W J r ↔ ∃ T⊆J, T.card=r ∧ W⊆Ssc.covered sets T := by sorry
