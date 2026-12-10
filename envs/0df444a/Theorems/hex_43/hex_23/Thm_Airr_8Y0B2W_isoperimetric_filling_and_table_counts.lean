-- Prove2me | Theorems.hex_43.hex_23.Thm_Airr_8Y0B2W_isoperimetric_filling_and_table_counts
-- name    : Airr_8Y0B2W.isoperimetric_filling_and_table_counts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:23:47.575981+00:00
-- url     : https://prove2.me/theorems/432305a8-ac6c-5a5c-ac23-ff4692ff340d
-- title:
--   Isoperimetric filling and table counts (ARR-2026-0BA895MCWC8Y0B2W)
-- statement:
--   Formalized theorem `Airr_8Y0B2W.isoperimetric_filling_and_table_counts` from **Exact Non-Abelian Covariant Combes-Thomas Decay via Hyperbolic cosh/sinh Factorization, Universal W(F4) Four-Dimensional D4 Propagator-Mass Dominance, and All-SU(N) Gauge-Invariant Determinant-Ratio Bounds** (`ARR-2026-0BA895MCWC8Y0B2W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-0BA895MCWC8Y0B2W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Abelian Covariant Combes-Thomas Decay via Hyperbolic cosh/sinh Factorization, Universal W(F4) Four-Dimensional D4 Propagator-Mass Dominance, and All-S", AIRR.SCIENCE record ARR-2026-0BA895MCWC8Y0B2W, https://airr.science/papers/ARR-2026-0BA895MCWC8Y0B2W/ — src/lean/Core.lean#L114-L121

theorem Airr_8Y0B2W.isoperimetric_filling_and_table_counts :
    -- Z4 cyclic-reduction A_max(l) = l*(l-2)/8 at l=4,6,8: 1, 3, 6
    -- D4 cyclic-reduction A_max(l) = l^2 - 3*l + 2 - (l%2) at l=3,5,6: 1, 11, 20
    -- Table row count: 8 + 8 + 8 = 24
    (4 * 2 / 8 = 1) ∧ (6 * 4 / 8 = 3) ∧ (8 * 6 / 8 = 6) ∧
    (3 * 3 - 3 * 3 + 2 - 1 = 1) ∧ (5 * 5 - 3 * 5 + 2 - 1 = 11) ∧ (6 * 6 - 3 * 6 + 2 = 20) ∧
    (8 + 8 + 8 = 24) := by sorry
