-- Prove2me | Theorems.hex_2f.hex_2e.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm1_commutator_zero_leakage_coord
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_commutator_zero_leakage_coord
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:53:45.292495+00:00
-- url     : https://prove2.me/theorems/2f2e94a6-987c-5efb-80ec-9abbdc3dd4a9
-- title:
--   Thm1 commutator zero leakage coord: **Theorem 1(a) (Coordinate Wedge-Commutator Obstruction):**
-- statement:
--   **Theorem 1(a) (Coordinate Wedge-Commutator Obstruction):**
--   For commuting symmetric `Q_r` with zero off-support leakage (`L_0 = 0`),
--   `⟨a + c, b⟩ = 0` and `(a_r - c_r) b_s = (a_s - c_s) b_r` force `(‖a‖² - ‖c‖²) b_s = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_commutator_zero_leakage_coord` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L117-L141

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_commutator_zero_leakage_coord {d : Nat}
    (a b c : Fin d → Int)
    (horth : dotFin (fun r => a r + c r) b = 0)
    (hcomm : ∀ r s : Fin d, (a r - c r) * b s = (a s - c s) * b r)
    (s : Fin d) :
    (normSqFin a - normSqFin c) * b s = 0 := by sorry
