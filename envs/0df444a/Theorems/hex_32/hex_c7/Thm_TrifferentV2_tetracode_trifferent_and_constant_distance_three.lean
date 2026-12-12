-- Prove2me | Theorems.hex_32.hex_c7.Thm_TrifferentV2_tetracode_trifferent_and_constant_distance_three
-- name    : TrifferentV2.tetracode_trifferent_and_constant_distance_three
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:25:54.636475+00:00
-- url     : https://prove2.me/theorems/32c7bec3-a9b2-5436-9d5b-abcb855173fb
-- title:
--   Tetracode trifferent and constant distance three: **Theorem 11** (Tetracode Trifference, Constant Distance 3, Rainbow-iff-Distinct,
-- statement:
--   **Theorem 11** (Tetracode Trifference, Constant Distance 3, Rainbow-iff-Distinct,
--       and Zero-Single-Box Profile).
--       The 9-word ternary tetracode is a valid `IsTrifferentCode 4` with exact constant
--       Hamming distance 3, exact rainbow-iff-distinct equivalence on all 729 triples, and
--       exact binary-box counts `(Z, S, D) = (9, 0, 72)` (zero single-occupied boxes).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TrifferentV2.tetracode_trifferent_and_constant_distance_three` from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L913-L935

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.tetracode_trifferent_and_constant_distance_three :
    IsTrifferentCode 4 tetracode ∧
    tetracode.length = 9 ∧
    (∀ x ∈ tetracode, ∀ y ∈ tetracode, x ≠ y → hammingDist x y = 3) ∧
    (∀ x ∈ tetracode, ∀ y ∈ tetracode, ∀ z ∈ tetracode,
      trifferentAt x y z = true ↔ (x ≠ y ∧ y ≠ z ∧ x ≠ z)) ∧
    countZeroBoxes 4 tetracode = 9 ∧
    countSingleBoxes 4 tetracode = 0 ∧
    countDoubleBoxes 4 tetracode = 72 := by sorry
