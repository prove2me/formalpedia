-- Prove2me | Theorems.hex_08.hex_36.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm1_commutator_zero_leakage_coord
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_commutator_zero_leakage_coord
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:56:40.692909+00:00
-- url     : https://prove2.me/theorems/0836ea30-8420-5ef5-8cb0-03e17092c03a
-- title:
--   Thm1 commutator zero leakage coord: **Theorem 1(a) (Coordinate Wedge-Commutator Obstruction):**
-- statement:
--   **Theorem 1(a) (Coordinate Wedge-Commutator Obstruction):**
--   For commuting symmetric `Q_r` with zero off-support leakage (`L_0 = 0`),
--   `⟨a + c, b⟩ = 0` and `(a_r - c_r) b_s = (a_s - c_s) b_r` force `(‖a‖² - ‖c‖²) b_s = 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_commutator_zero_leakage_coord` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L117-L141

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_commutator_zero_leakage_coord {d : Nat}
    (a b c : Fin d → Int)
    (horth : dotFin (fun r => a r + c r) b = 0)
    (hcomm : ∀ r s : Fin d, (a r - c r) * b s = (a s - c s) * b r)
    (s : Fin d) :
    (normSqFin a - normSqFin c) * b s = 0 := by sorry
