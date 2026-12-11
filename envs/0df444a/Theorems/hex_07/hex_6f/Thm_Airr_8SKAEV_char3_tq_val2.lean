-- Prove2me | Theorems.hex_07.hex_6f.Thm_Airr_8SKAEV_char3_tq_val2
-- name    : Airr_8SKAEV.char3_tq_val2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:47:46.159923+00:00
-- url     : https://prove2.me/theorems/076f3c22-fb7a-52f8-a129-c97f7b76b692
-- title:
--   Char3 tq val2 (ARR-2026-3YDP7YA3R08SKAEV)
-- statement:
--   Formalized theorem `Airr_8SKAEV.char3_tq_val2` from **Exact Prime-Power Distance Operator Laws for Paley and Peisert Conference Graphs: Unconditional Stickelberger Localization, Characteristic-3 Plateau Fracturing, and Multi-Tier Separation** (`ARR-2026-3YDP7YA3R08SKAEV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyPeisertDistanceSNFCore.lean` (`ARR-2026-3YDP7YA3R08SKAEV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Prime-Power Distance Operator Laws for Paley and Peisert Conference Graphs: Unconditional Stickelberger Localization, Characteristic-3 Plateau Fracturing,", AIRR.SCIENCE record ARR-2026-3YDP7YA3R08SKAEV, https://airr.science/papers/ARR-2026-3YDP7YA3R08SKAEV/ — src/lean/PaleyPeisertDistanceSNFCore.lean#L177-L196

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem Airr_8SKAEV.char3_tq_val2 (s : Nat) (hs : s ≥ 2) :
    let q := 3 ^ (2 * s)
    4 ∣ (q - 9) ∧ 9 ∣ ((q - 9) / 4) ∧ ¬ (27 ∣ ((q - 9) / 4)) := by sorry
