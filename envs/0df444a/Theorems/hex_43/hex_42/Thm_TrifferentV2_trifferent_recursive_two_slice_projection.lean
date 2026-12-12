-- Prove2me | Theorems.hex_43.hex_42.Thm_TrifferentV2_trifferent_recursive_two_slice_projection
-- name    : TrifferentV2.trifferent_recursive_two_slice_projection
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:27:13.7255+00:00
-- url     : https://prove2.me/theorems/43424a0d-61b8-5002-9ff9-b2301261e646
-- title:
--   Trifferent recursive two slice projection: **Theorem 5** (Universal Two-Slice Projection & Disjointness Lemma)
-- statement:
--   **Theorem 5** (Universal Two-Slice Projection & Disjointness Lemma).
--       Let `C ⊆ {0,1,2}^{n+1}` be a trifferent code and `a ≠ b ∈ {0,1,2}` be two distinct
--       first symbols. Whenever `|C_a| + |C_b| ≥ 3`, the tail sets `sliceTails a C` and
--       `sliceTails b C` are disjoint and their concatenation is a valid trifferent code
--       of length `n` and cardinality `|C_a| + |C_b|`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TrifferentV2.trifferent_recursive_two_slice_projection` from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L528-L611

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.trifferent_recursive_two_slice_projection (n : Nat) (C : List Word)
    (hC : IsTrifferentCode (n + 1) C) (a b : Sym) (hab : a ≠ b)
    (hge3 : (sliceTails a C).length + (sliceTails b C).length ≥ 3) :
    (∀ w, w ∈ sliceTails a C → w ∉ sliceTails b C) ∧
    IsTrifferentCode n (sliceTails a C ++ sliceTails b C) ∧
    (sliceTails a C ++ sliceTails b C).length = (sliceTails a C).length + (sliceTails b C).length := by sorry
