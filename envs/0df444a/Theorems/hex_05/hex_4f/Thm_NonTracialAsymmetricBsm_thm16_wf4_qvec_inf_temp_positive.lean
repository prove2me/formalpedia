-- Prove2me | Theorems.hex_05.hex_4f.Thm_NonTracialAsymmetricBsm_thm16_wf4_qvec_inf_temp_positive
-- name    : NonTracialAsymmetricBsm.thm16_wf4_qvec_inf_temp_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:16:44.104342+00:00
-- url     : https://prove2.me/theorems/054f19e4-ba3f-51b1-b054-1799c56dea34
-- title:
--   Thm16 wf4 qvec inf temp positive: Theorem 16 (Infinite-Temperature Positivity of Q_vec(g, g) for ALL g > 0):
-- statement:
--   Theorem 16 (Infinite-Temperature Positivity of Q_vec(g, g) for ALL g > 0):
--       At al = be = g > 0 (infinite temperature z = 1):
--         wf4VecDetNum(g, g) = 16*g^5 + 60*g^4 + 100*g^3 + 115*g^2 + 90*g + 35 > 0,
--         wf4VecTrNum(g, g)  = 12*g^4 + 32*g^3 + 43*g^2 + 40*g + 27 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm16_wf4_qvec_inf_temp_positive` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L354-L377

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm16_wf4_qvec_inf_temp_positive (g : Int) (hg : 0 ≤ g) :
    wf4VecDetNum g g = ((((16 * g + 60) * g + 100) * g + 115) * g + 90) * g + 35 ∧
    wf4VecTrNum g g = (((12 * g + 32) * g + 43) * g + 40) * g + 27 ∧
    0 < wf4VecDetNum g g ∧ 0 < wf4VecTrNum g g := by sorry
