-- Prove2me | Theorems.hex_3b.hex_56.Thm_TrifferentV2_sliceTails_sum_length
-- name    : TrifferentV2.sliceTails_sum_length
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:26:56.450967+00:00
-- url     : https://prove2.me/theorems/3b5690f6-f20c-5df6-b45a-763045841293
-- title:
--   Slice Tails sum length (ARR-2026-2CVQQQDQ0N9S3TDX)
-- statement:
--   Formalized theorem `TrifferentV2.sliceTails_sum_length` from **Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lean 4** (`ARR-2026-2CVQQQDQ0N9S3TDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L486-L508

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.sliceTails_sum_length (n : Nat) (C : List Word)
    (hlen : ∀ x ∈ C, x.length = n + 1) :
    (sliceTails 0 C).length + (sliceTails 1 C).length + (sliceTails 2 C).length = C.length := by sorry
