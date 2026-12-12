-- Prove2me | Theorems.hex_0c.hex_1c.Thm_Airr_9S1RQJ_SchurGramHouseholderPEnergy_thm2_dim3_miracle_cancel
-- name    : Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_dim3_miracle_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:55:17.409254+00:00
-- url     : https://prove2.me/theorems/0c1cb2a3-205f-5a8a-9f4f-aea3cc993650
-- title:
--   Thm2 dim3 miracle cancel: **Theorem 2(b) (Dimension-3 Miracle Cancellation — Homogenized):**
-- statement:
--   **Theorem 2(b) (Dimension-3 Miracle Cancellation — Homogenized):**
--   Clearing denominators of `1/(1 - τ) + (τ + 2z)/(τ² + τ + z) - 2 = (2τ³ + z)/((1 - τ)(τ² + τ + z))`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_dim3_miracle_cancel` from `src/lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-4CT475SYD69S1RQJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(infty)=2), Parity Sign-Alternating Dual Polar Graphs ^2A_{2d-1}(s), ", AIRR.SCIENCE record ARR-2026-4CT475SYD69S1RQJ, https://airr.science/papers/ARR-2026-4CT475SYD69S1RQJ/ — src/lean/SchurGramHouseholderPEnergy.lean#L212-L231

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_dim3_miracle_cancel (tau z S : Int) :
    S * (tau * tau + S * tau + z) + (S - tau) * (S * tau + 2 * z)
      - 2 * (S - tau) * (tau * tau + S * tau + z) = 2 * tau * tau * tau + S * z := by sorry
