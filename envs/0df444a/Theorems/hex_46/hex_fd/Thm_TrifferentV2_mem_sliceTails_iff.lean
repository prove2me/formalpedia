-- Prove2me | Theorems.hex_46.hex_fd.Thm_TrifferentV2_mem_sliceTails_iff
-- name    : TrifferentV2.mem_sliceTails_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:25:31.269846+00:00
-- url     : https://prove2.me/theorems/46fda311-a992-5e05-89ec-81d7aba1f366
-- title:
--   Mem slice Tails iff (ARR-2026-2CVQQQDQ0N9S3TDX)
-- statement:
--   Formalized theorem `TrifferentV2.mem_sliceTails_iff` from **Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lean 4** (`ARR-2026-2CVQQQDQ0N9S3TDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L435-L462

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.mem_sliceTails_iff (a : Sym) (C : List Word) (w : Word) :
    w ∈ sliceTails a C ↔ (a :: w) ∈ C := by sorry
