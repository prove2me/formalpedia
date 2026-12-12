-- Prove2me | Theorems.hex_17.hex_dd.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm3_householder_O26_refutes_19_10
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O26_refutes_19_10
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:56:00.212194+00:00
-- url     : https://prove2.me/theorems/17dd8a41-e92d-5e11-9bb7-76523a267b58
-- title:
--   Thm3 householder O26 refutes 19 10: **Theorem 3(f) (Zero-Axiom Refutation in `O_{26}` at `p = 19/10 = 1.90`):**
-- statement:
--   **Theorem 3(f) (Zero-Axiom Refutation in `O_{26}` at `p = 19/10 = 1.90`):**
--   `k = 25`, `τ = 23/48`, `y = 1/10000`, `z = 3333/80000`, `α = 1026786317 / 24648008283`, `scale = 10^9`.
--   Certifies `(k-1)z + y = 1`, exact secular law, and `α^{9/10} > 24 * z^{19/10} + y^{19/10}` (`57243698 < 57243794`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O26_refutes_19_10` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L645-L659

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm3_householder_O26_refutes_19_10 :
    24 * 3333 * 10000 + 1 * 80000 = 80000 * 10000 ∧
    4 * 24648008283 * (48 - 23) * (23 * 80000 + 48 * 3333) * (23 * 10000 + 48 * 1) =
      (24648008283 + 1026786317) * (
        48 * (23 * 80000 + 48 * 3333) * (23 * 10000 + 48 * 1)
        + 24 * 3333 * 48 * (48 - 23) * (23 * 10000 + 48 * 1)
        + 1 * 48 * (48 - 23) * (23 * 80000 + 48 * 3333)) ∧
    (57243794 : Nat) ^ 10 * 24648008283 ^ 9 ≤ 1026786317 ^ 9 * (10 ^ 9) ^ 10 ∧
    3333 ^ 19 * (10 ^ 9) ^ 10 ≤ 2385153 ^ 10 * 80000 ^ 19 ∧
    1 ^ 19 * (10 ^ 9) ^ 10 ≤ 26 ^ 10 * 10000 ^ 19 ∧
    24 * 2385153 + 26 < 57243794 := by sorry
