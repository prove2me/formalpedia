-- Prove2me | Theorems.hex_1d.hex_e9.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_dotFin_zero_left
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_zero_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:55:04.759945+00:00
-- url     : https://prove2.me/theorems/1de9e603-6b45-5910-89db-d255691d77fa
-- title:
--   Dot Fin zero left (ARR-2026-4CT475SYD69S1RQJ)
-- statement:
--   Formalized theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_zero_left` from **Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), and Exact Algebraic n_twin <= 7 Closure for Vector-Chromatic p-Energy Bounds** (`ARR-2026-4CT475SYD69S1RQJ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L110-L115

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_zero_left : {d : Nat} → (b : Fin d → Int) →
    dotFin (fun _ => 0) b = 0 := by sorry
