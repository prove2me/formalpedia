-- Prove2me | Theorems.hex_33.hex_42.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm2_bridge_discriminant_nonneg
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_bridge_discriminant_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:54:14.508204+00:00
-- url     : https://prove2.me/theorems/33420077-620c-5656-be7c-6049fad9956c
-- title:
--   Thm2 bridge discriminant nonneg: **Theorem 2(d) (Exact Discriminant Positivity `27 S^3 (u^2 + 3 S^2)(3 S^2 - 2 u^2)^2 ≥ 4 (4 S^3 - u^3)^3`):**
-- statement:
--   **Theorem 2(d) (Exact Discriminant Positivity `27 S^3 (u^2 + 3 S^2)(3 S^2 - 2 u^2)^2 ≥ 4 (4 S^3 - u^3)^3`):**
--   For all integers `0 ≤ u ≤ S`, with exact `(S - u)` factorization and margin `473 - 460 = 13`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_bridge_discriminant_nonneg` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L268-L435

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm2_bridge_discriminant_nonneg (u S : Int) (hu : 0 ≤ u) (huS : u ≤ S) :
    0 ≤ 27 * S ^ 3 * (u ^ 2 + 3 * S ^ 2) * (3 * S ^ 2 - 2 * u ^ 2) ^ 2
        - 4 * (4 * S ^ 3 - u ^ 3) ^ 3 := by sorry
