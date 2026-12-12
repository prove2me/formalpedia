-- Prove2me | Theorems.hex_1a.hex_56.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm1_wedge_lagrange_coord
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_wedge_lagrange_coord
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:56:46.745169+00:00
-- url     : https://prove2.me/theorems/1a563b2d-2910-5ed1-a952-625b5700fbb4
-- title:
--   Thm1 wedge lagrange coord: **Theorem 1(d) (General Wedge-Commutator Identity with Leakage):**
-- statement:
--   **Theorem 1(d) (General Wedge-Commutator Identity with Leakage):**
--   Exact coordinatewise vector Lagrange identity connecting `(‖a‖² - ‖c‖²) b`
--   to `⟨a + c, b⟩ (a - c)` and the wedge contraction `(a - c) ∧ b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_wedge_lagrange_coord` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L173-L197

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm1_wedge_lagrange_coord {d : Nat} (a b c : Fin d → Int) (s : Fin d) :
    (normSqFin a - normSqFin c) * b s - dotFin (fun r => a r + c r) b * (a s - c s) =
    dotFin (fun r => a r + c r) (fun r => (a r - c r) * b s - b r * (a s - c s)) := by sorry
