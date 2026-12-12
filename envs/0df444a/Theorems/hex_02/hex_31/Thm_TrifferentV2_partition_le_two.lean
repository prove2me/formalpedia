-- Prove2me | Theorems.hex_02.hex_31.Thm_TrifferentV2_partition_le_two
-- name    : TrifferentV2.partition_le_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:25:22.106495+00:00
-- url     : https://prove2.me/theorems/0231fa66-f3c7-5c08-be84-a03f7ee18325
-- title:
--   Partition le two (ARR-2026-2CVQQQDQ0N9S3TDX)
-- statement:
--   Formalized theorem `TrifferentV2.partition_le_two` from **Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lean 4** (`ARR-2026-2CVQQQDQ0N9S3TDX`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L368-L386

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.partition_le_two (l : List Word) (f : Word → Nat)
    (hle : ∀ b ∈ l, f b ≤ 2) :
    l.countP (fun b => f b == 0) +
    l.countP (fun b => f b == 1) +
    l.countP (fun b => f b == 2) = l.length ∧
    l.countP (fun b => f b == 1) + 2 * l.countP (fun b => f b == 2) =
    sumNat l f := by sorry
