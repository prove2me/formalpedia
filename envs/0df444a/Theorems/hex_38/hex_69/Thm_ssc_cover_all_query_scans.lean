-- Prove2me | Theorems.hex_38.hex_69.Thm_ssc_cover_all_query_scans
-- name    : ssc_cover_all_query_scans
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:13.284714+00:00
-- url     : https://prove2.me/theorems/3869a5d8-df87-5d51-9738-ad20c386b486
-- title:
--   Combined subset-enumeration cost of the canonical membership tests
-- statement:
--   For S of size at most ell in a k-set system, the complete list of possible query universes has size m plus the size of S and each universe has at most k times ell elements. The total transitions of their subset counters are bounded by an explicit polynomial factor times two to the k ell.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Claim 4.4, canonical membership and counting queries, p. 8

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle
import Definitions.hex_9b.hex_b7.Def_SscCounter

theorem ssc_cover_all_query_scans {n m k ell : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m))
    (size : S.card ≤ ell) (arity : ∀ j∈S, (sets j).card ≤ k) :
    let q := Ssc.CoverOracle.queryWindows sets S
    q.length=m+S.card ∧ (∀ W∈q, W.card ≤ k*ell) ∧
    ∃ cost : Finset (Fin n)→ℕ,
      (∀ W∈q, Ssc.HaltsUsing Ssc.assignmentCounter (Ssc.counterInput W.card) (fun b=>b=[]) (cost W) (W.card+2)) ∧
      (q.map cost).sum≤(m+S.card)*((3*(k*ell)+4)*2^(k*ell)+1) := by sorry
