-- Prove2me | Theorems.hex_2c.hex_e9.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm2_bridge_discriminant_nonneg
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_bridge_discriminant_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:57:11.030135+00:00
-- url     : https://prove2.me/theorems/2ce92d43-5c48-58a7-87c7-a1434481ca06
-- title:
--   Thm2 bridge discriminant nonneg: **Theorem 2(d) (Exact Discriminant Positivity `27 S^3 (u^2 + 3 S^2)(3 S^2 - 2 u^2)^2 ≥ 4 (4 S^3 - u^3)^3`):**
-- statement:
--   **Theorem 2(d) (Exact Discriminant Positivity `27 S^3 (u^2 + 3 S^2)(3 S^2 - 2 u^2)^2 ≥ 4 (4 S^3 - u^3)^3`):**
--   For all integers `0 ≤ u ≤ S`, with exact `(S - u)` factorization and margin `473 - 460 = 13`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_bridge_discriminant_nonneg` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L268-L435

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_bridge_discriminant_nonneg (u S : Int) (hu : 0 ≤ u) (huS : u ≤ S) :
    0 ≤ 27 * S ^ 3 * (u ^ 2 + 3 * S ^ 2) * (3 * S ^ 2 - 2 * u ^ 2) ^ 2
        - 4 * (4 * S ^ 3 - u ^ 3) ^ 3 := by sorry
