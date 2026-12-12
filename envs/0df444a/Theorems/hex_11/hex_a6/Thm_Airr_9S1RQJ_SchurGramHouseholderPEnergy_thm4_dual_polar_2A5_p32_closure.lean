-- Prove2me | Theorems.hex_11.hex_a6.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm4_dual_polar_2A5_p32_closure
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_p32_closure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:56:17.169461+00:00
-- url     : https://prove2.me/theorems/11a6a357-8efe-525b-afec-da43ec21b13e
-- title:
--   Thm4 dual polar 2 A5 p32 closure: **Theorem 4(b) (Zero-Axiom Exact Both-Direction `p = 3/2` Closure for `^2A_5(2)`):**
-- statement:
--   **Theorem 4(b) (Zero-Axiom Exact Both-Direction `p = 3/2` Closure for `^2A_5(2)`):**
--   1. Direction 1 (`E_{3/2}^+ ≤ √2 E_{3/2}^-`) reduces to `81 ≤ 22√6 + 5√42`,
--      certified via `53^2 < 22^2 * 6`, `32^2 < 5^2 * 42`, `81 < 53 + 32`.
--   2. Direction 2 (`E_{3/2}^- ≤ √2 E_{3/2}^+`) reduces to `44√3 + 9√21 ≤ 162√2`,
--      certified via `44^2 * 3 < 77^2`, `9^2 * 21 < 42^2`, `77 + 42 < 229`, `229^2 < 162^2 * 2`.
--   3. Spectral sanity checks: `tr(A) = 0`, `∑ m_j = 891`, `tr(A^2) = 891 * 42`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_p32_closure` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L686-L703

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_p32_closure :
    53 ^ 2 < 22 ^ 2 * 6 ∧
    32 ^ 2 < 5 ^ 2 * 42 ∧
    81 < 53 + 32 ∧
    44 ^ 2 * 3 < 77 ^ 2 ∧
    9 ^ 2 * 21 < 42 ^ 2 ∧
    77 + 42 < 229 ∧
    229 ^ 2 < 162 ^ 2 * 2 ∧
    1 * 42 + 252 * 9 = 616 * 3 + 22 * 21 ∧
    1 + 252 + 616 + 22 = 891 ∧
    1 * 42 ^ 2 + 252 * 9 ^ 2 + 616 * 3 ^ 2 + 22 * 21 ^ 2 = 891 * 42 := by sorry
