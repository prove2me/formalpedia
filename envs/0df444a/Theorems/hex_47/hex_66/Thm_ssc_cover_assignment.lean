-- Prove2me | Theorems.hex_47.hex_66.Thm_ssc_cover_assignment
-- name    : ssc_cover_assignment
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:20.429174+00:00
-- url     : https://prove2.me/theorems/4766e097-751e-5ca3-ade0-7125e7ccaf08
-- title:
--   Set cover budgets are equivalent to assignments with few distinct values
-- statement:
--   A family covers the universe with at most $r$ sets exactly when every element can be assigned to a containing input set and the assignment uses at most $r$ different indices.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Lemma 4.5, semi-matching characterization, p. 8

import Definitions.hex_9e.hex_cb.Def_SscFamilies

theorem ssc_cover_assignment {n m : ℕ} (sets : Fin m → Finset (Fin n)) (r : ℕ) :
    (∃ S : Finset (Fin m), Ssc.covered sets S = Finset.univ ∧ S.card ≤ r) ↔
    (∃ assign : Fin n → Fin m, (∀ u, u ∈ sets (assign u)) ∧
      (Finset.univ.image assign).card ≤ r) := by sorry
