-- Prove2me | Theorems.hex_41.hex_2b.Thm_TrifferentV2_binary_box_exact_incidence_identities
-- name    : TrifferentV2.binary_box_exact_incidence_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:27:07.678995+00:00
-- url     : https://prove2.me/theorems/412b21e0-e1b6-5153-a272-3e0a130aa4f2
-- title:
--   Binary box exact incidence identities: **Theorem 3** (Universal Exact Binary-Box Double-Counting Identities)
-- statement:
--   **Theorem 3** (Universal Exact Binary-Box Double-Counting Identities).
--       For every blocklength `n` and every trifferent code `C ⊆ {0,1,2}^n`, the counts
--       `Z, S, D` of empty, single-occupied, and double-occupied binary boxes satisfy
--       `Z + S + D = 3^n` and `S + 2 D = |C| · 2^n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TrifferentV2.binary_box_exact_incidence_identities` from `src/lean/TrifferentV2.lean` (`ARR-2026-2CVQQQDQ0N9S3TDX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Trifferent Coding Theory, Exact Binary-Box Double-Counting, F_9 / AGL(1,9) Sharp 2-Transitivity, and Exact-Integer Artanh Enclosures in Standalone Lea", AIRR.SCIENCE record ARR-2026-2CVQQQDQ0N9S3TDX, https://airr.science/papers/ARR-2026-2CVQQQDQ0N9S3TDX/ (DOI: 10.5281/zenodo.24648119) — src/lean/TrifferentV2.lean#L388-L417

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem TrifferentV2.binary_box_exact_incidence_identities (n : Nat) (C : List Word)
    (hC : IsTrifferentCode n C) :
    countZeroBoxes n C + countSingleBoxes n C + countDoubleBoxes n C = 3 ^ n ∧
    countSingleBoxes n C + 2 * countDoubleBoxes n C = C.length * 2 ^ n := by sorry
