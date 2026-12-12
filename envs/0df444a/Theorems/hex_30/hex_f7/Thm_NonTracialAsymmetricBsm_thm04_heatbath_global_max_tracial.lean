-- Prove2me | Theorems.hex_30.hex_f7.Thm_NonTracialAsymmetricBsm_thm04_heatbath_global_max_tracial
-- name    : NonTracialAsymmetricBsm.thm04_heatbath_global_max_tracial
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:16:02.601091+00:00
-- url     : https://prove2.me/theorems/30f74a7e-b373-527e-9504-c47810c536d9
-- title:
--   Thm04 heatbath global max tracial: Theorem 4 (Global Tracial Maximum of Heat-Bath L_sigma for ALL N >= 3):
-- statement:
--   Theorem 4 (Global Tracial Maximum of Heat-Bath L_sigma for ALL N >= 3):
--       After Jensen's reduction to the symmetric 2-level state pi_0 = p, pi_j = (1-p)/(N-1),
--       substitute N = m + 3 (m >= 0) and p = (1 + t*(N-1))/N with t = a/b in (0, 1).
--       The cleared-denominator difference k_unif(N) - k_sym(p, N) has numerator
--         a * (m+1) * (m+2)^2 * ((m^2 + 5*m + 7)*a + (m + 4)*b) > 0
--       and denominator
--         b * (m+3)^2 * (b*(m+2)^2*(m+3) + a*(m+1)*(m+2)*(m^2+3*m+3)) > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialAsymmetricBsm.thm04_heatbath_global_max_tracial` from `lean/NonTracialAsymmetricQuantumBsm.lean` (`ARR-2026-6FWGPKZRVA9DF9PZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Asymmetric Non-Tracial Quantum Bochner-Sherman-Morrison Master Equation: Dephasing-Removal Collapse on Complete Thermal Graphs, Secularization-Induced Sign ", AIRR.SCIENCE record ARR-2026-6FWGPKZRVA9DF9PZ, https://airr.science/papers/ARR-2026-6FWGPKZRVA9DF9PZ/ — lean/NonTracialAsymmetricQuantumBsm.lean#L90-L119

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem NonTracialAsymmetricBsm.thm04_heatbath_global_max_tracial (m a b : Int)
    (hm : 0 ≤ m) (ha : 0 < a) (hb : 0 < b) :
    0 < a * (m + 1) * ((m + 2) * (m + 2)) * (((m * m + 5 * m + 7) * a) + (m + 4) * b) ∧
    0 < ((m + 3) * (m + 3)) *
        (b * ((m + 2) * (m + 2) * (m + 3)) + a * ((m + 1) * (m + 2) * (m * m + 3 * m + 3))) := by sorry
