-- Prove2me | Theorems.hex_28.hex_29.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm3_householder_O6_refutes_31_20
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O6_refutes_31_20
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:52:31.387228+00:00
-- url     : https://prove2.me/theorems/2829fa92-1f1c-5d0e-9b24-d756fcc3dc23
-- title:
--   Thm3 householder O6 refutes 31 20: **Theorem 3(c) (Zero-Axiom Refutation in `O_6` at `p = 31/20 = 1.55 > 3/2`!!):**
-- statement:
--   **Theorem 3(c) (Zero-Axiom Refutation in `O_6` at `p = 31/20 = 1.55 > 3/2`!!):**
--   `k = 5`, `τ = 3/8`, `y = 1/1000`, `z = 999/4000`, `α = 1250171 / 5013989`, `scale = 10^6`.
--   Certifies `(k-1)z + y = 1`, exact secular law, and `α^{11/20} > 4 * z^{31/20} + y^{31/20}` (`465819 < 465835`),
--   breaking `p = 3/2` inside `O_6 ⊂ S_6`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O6_refutes_31_20` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L596-L611

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm3_householder_O6_refutes_31_20 :
    4 * 999 * 1000 + 1 * 4000 = 4000 * 1000 ∧
    4 * 5013989 * (8 - 3) * (3 * 4000 + 8 * 999) * (3 * 1000 + 8 * 1) =
      (5013989 + 1250171) * (
        8 * (3 * 4000 + 8 * 999) * (3 * 1000 + 8 * 1)
        + 4 * 999 * 8 * (8 - 3) * (3 * 1000 + 8 * 1)
        + 1 * 8 * (8 - 3) * (3 * 4000 + 8 * 999)) ∧
    (465835 : Nat) ^ 20 * 5013989 ^ 11 ≤ 1250171 ^ 11 * (10 ^ 6) ^ 20 ∧
    999 ^ 31 * (10 ^ 6) ^ 20 ≤ 116449 ^ 20 * 4000 ^ 31 ∧
    1 ^ 31 * (10 ^ 6) ^ 20 ≤ 23 ^ 20 * 1000 ^ 31 ∧
    4 * 116449 + 23 < 465835 := by sorry
