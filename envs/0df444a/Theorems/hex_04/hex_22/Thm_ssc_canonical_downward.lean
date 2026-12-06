-- Prove2me | Theorems.hex_04.hex_22.Thm_ssc_canonical_downward
-- name    : ssc_canonical_downward
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:24.296466+00:00
-- url     : https://prove2.me/theorems/0422edf3-d0c8-5137-b99d-7c712ee90c9c
-- title:
--   Canonical covers are closed under taking subsets
-- statement:
--   Every subfamily of a minimum-weight cover of its union is a minimum-weight cover of its own union, with the paper's additive index weights.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.2, p. 7

import Definitions.hex_9e.hex_cb.Def_SscFamilies

theorem ssc_canonical_downward {n m : ℕ} (sets : Fin m → Finset (Fin n)) {S T : Finset (Fin m)}
    (hS : Ssc.canonical sets S) (hTS : T ⊆ S) : Ssc.canonical sets T := by sorry
