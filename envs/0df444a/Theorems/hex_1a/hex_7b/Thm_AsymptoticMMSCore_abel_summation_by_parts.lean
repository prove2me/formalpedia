-- Prove2me | Theorems.hex_1a.hex_7b.Thm_AsymptoticMMSCore_abel_summation_by_parts
-- name    : AsymptoticMMSCore.abel_summation_by_parts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:45:06.613921+00:00
-- url     : https://prove2.me/theorems/1a7b203b-c0c8-5a5d-81a9-e936466dab0a
-- title:
--   Abel summation by parts: Theorem 1 (Universal Abel Summation by Parts over Arbitrary Dimension n):
-- statement:
--   Theorem 1 (Universal Abel Summation by Parts over Arbitrary Dimension n):
--       For EVERY n in Nat and ANY sequences a : Fin n -> Int, b : Fin (n + 1) -> Int:
--         sum_{i < n} a_i * b_i + sum_{i < n} P(i+1) * (b_{i+1} - b_i) = P(n) * b_n,
--       where P(k) = sum_{j < k} a_j!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AsymptoticMMSCore.abel_summation_by_parts` from `lean/AsymptoticMMSCore.lean` (`ARR-2026-5V4TDD4KME94RA75`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Asymptotic (1-epsilon)-MMS Allocations", AIRR.SCIENCE record ARR-2026-5V4TDD4KME94RA75, https://airr.science/papers/ARR-2026-5V4TDD4KME94RA75/ (DOI: 10.5281/zenodo.24646455) â€” lean/AsymptoticMMSCore.lean#L28-L91

import Definitions.hex_ed.hex_80.Def_AsymptoticMMSCore_94RA75

open AsymptoticMMSCore

theorem AsymptoticMMSCore.abel_summation_by_parts :
    ∀ (n : Nat) (a : Fin n → Int) (b : Fin (n + 1) → Int),
      sumFin (fun i : Fin n => a i * b i.castSucc) +
      sumFin (fun i : Fin n => prefSum a (i.val + 1) * (b i.succ - b i.castSucc)) =
      prefSum a n * b (Fin.last n) := by sorry
