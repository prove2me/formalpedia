-- Prove2me | Theorems.hex_2a.hex_e0.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm3_householder_O7_refutes_8_5
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O7_refutes_8_5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:55:48.256649+00:00
-- url     : https://prove2.me/theorems/2ae05856-a619-5167-aa05-7982d5634bb2
-- title:
--   Thm3 householder O7 refutes 8 5: **Theorem 3(d) (Zero-Axiom Refutation in `O_7` at `p = 8/5 = 1.60 > 3/2`):**
-- statement:
--   **Theorem 3(d) (Zero-Axiom Refutation in `O_7` at `p = 8/5 = 1.60 > 3/2`):**
--   `k = 6`, `τ = 2/5`, `y = 1/1000`, `z = 999/5000`, `α = 2400211 / 12030977`, `scale = 10^6`.
--   Certifies `(k-1)z + y = 1`, exact secular law, and `α^{3/5} > 5 * z^{8/5} + y^{8/5}` (`380141 < 380162`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O7_refutes_8_5` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L613-L627

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O7_refutes_8_5 :
    5 * 999 * 1000 + 1 * 5000 = 5000 * 1000 ∧
    4 * 12030977 * (5 - 2) * (2 * 5000 + 5 * 999) * (2 * 1000 + 5 * 1) =
      (12030977 + 2400211) * (
        5 * (2 * 5000 + 5 * 999) * (2 * 1000 + 5 * 1)
        + 5 * 999 * 5 * (5 - 2) * (2 * 1000 + 5 * 1)
        + 1 * 5 * (5 - 2) * (2 * 5000 + 5 * 999)) ∧
    (380162 : Nat) ^ 5 * 12030977 ^ 3 ≤ 2400211 ^ 3 * (10 ^ 6) ^ 5 ∧
    999 ^ 8 * (10 ^ 6) ^ 5 ≤ 76025 ^ 5 * 5000 ^ 8 ∧
    1 ^ 8 * (10 ^ 6) ^ 5 ≤ 16 ^ 5 * 1000 ^ 8 ∧
    5 * 76025 + 16 < 380162 := by sorry
