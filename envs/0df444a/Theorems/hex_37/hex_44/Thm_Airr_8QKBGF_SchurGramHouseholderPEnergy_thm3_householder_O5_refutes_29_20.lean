-- Prove2me | Theorems.hex_37.hex_44.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm3_householder_O5_refutes_29_20
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O5_refutes_29_20
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:52:20.27356+00:00
-- url     : https://prove2.me/theorems/37442cdc-ded6-5534-9cc7-5159f1f1022d
-- title:
--   Thm3 householder O5 refutes 29 20: **Theorem 3(b) (Zero-Axiom Refutation in `O_5` at `p = 29/20 < 3/2`):**
-- statement:
--   **Theorem 3(b) (Zero-Axiom Refutation in `O_5` at `p = 29/20 < 3/2`):**
--   `k = 4`, `τ = 1/3`, `y = 1/1000`, `z = 333/1000`, `α = 4001009 / 12038967`, `scale = 10^6`.
--   Certifies `(k-1)z + y = 1`, exact secular law, and `α^{9/20} > 3 * z^{29/20} + y^{29/20}` (`609114 < 609131`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O5_refutes_29_20` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L580-L594

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O5_refutes_29_20 :
    3 * 333 * 1000 + 1 * 1000 = 1000 * 1000 ∧
    4 * 12038967 * (3 - 1) * (1 * 1000 + 3 * 333) * (1 * 1000 + 3 * 1) =
      (12038967 + 4001009) * (
        3 * (1 * 1000 + 3 * 333) * (1 * 1000 + 3 * 1)
        + 3 * 333 * 3 * (3 - 1) * (1 * 1000 + 3 * 1)
        + 1 * 3 * (3 - 1) * (1 * 1000 + 3 * 333)) ∧
    (609131 : Nat) ^ 20 * 12038967 ^ 9 ≤ 4001009 ^ 9 * (10 ^ 6) ^ 20 ∧
    333 ^ 29 * (10 ^ 6) ^ 20 ≤ 203023 ^ 20 * 1000 ^ 29 ∧
    1 ^ 29 * (10 ^ 6) ^ 20 ≤ 45 ^ 20 * 1000 ^ 29 ∧
    3 * 203023 + 45 < 609131 := by sorry
