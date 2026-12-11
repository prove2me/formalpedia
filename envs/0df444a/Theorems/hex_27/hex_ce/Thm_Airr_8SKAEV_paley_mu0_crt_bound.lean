-- Prove2me | Theorems.hex_27.hex_ce.Thm_Airr_8SKAEV_paley_mu0_crt_bound
-- name    : Airr_8SKAEV.paley_mu0_crt_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:47:21.722918+00:00
-- url     : https://prove2.me/theorems/27ceb5b2-a316-5803-827e-5a13d3fe4ad3
-- title:
--   Paley mu0 crt bound (ARR-2026-3YDP7YA3R08SKAEV)
-- statement:
--   Formalized theorem `Airr_8SKAEV.paley_mu0_crt_bound` from **Exact Prime-Power Distance Operator Laws for Paley and Peisert Conference Graphs: Unconditional Stickelberger Localization, Characteristic-3 Plateau Fracturing, and Multi-Tier Separation** (`ARR-2026-3YDP7YA3R08SKAEV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PaleyPeisertDistanceSNFCore.lean` (`ARR-2026-3YDP7YA3R08SKAEV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Prime-Power Distance Operator Laws for Paley and Peisert Conference Graphs: Unconditional Stickelberger Localization, Characteristic-3 Plateau Fracturing,", AIRR.SCIENCE record ARR-2026-3YDP7YA3R08SKAEV, https://airr.science/papers/ARR-2026-3YDP7YA3R08SKAEV/ — src/lean/PaleyPeisertDistanceSNFCore.lean#L335-L382

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem Airr_8SKAEV.paley_mu0_crt_bound (p r : Nat) (hp : p ≥ 3) (hodd : p % 2 = 1) (hr : r ≥ 2) :
    2 * (((p + 1) / 2) ^ r) + 1 ≤ p ^ r := by sorry
