-- Prove2me | Theorems.hex_2c.hex_d2.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm2_householder_entrywise_decomp
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_householder_entrywise_decomp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:55:12.628655+00:00
-- url     : https://prove2.me/theorems/2cd2ba4d-5e0e-54a4-9adb-22fd74625972
-- title:
--   Thm2 householder entrywise decomp: **Theorem 2(a) (Householder Entrywise-Square Decomposition):**
-- statement:
--   **Theorem 2(a) (Householder Entrywise-Square Decomposition):**
--   `(1 - 2p)^2 = (1 - 4p) + 4p^2`, establishing `(I - 2ww^T)^{∘2} = diag(1 - 4p) + 4pp^T`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_householder_entrywise_decomp` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L201-L210

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_householder_entrywise_decomp (p : Int) :
    (1 - 2 * p) * (1 - 2 * p) = (1 - 4 * p) + 4 * p * p := by sorry
