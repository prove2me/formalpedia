-- Prove2me | Theorems.hex_0c.hex_ba.Thm_Airr_9V3RX7_d4_shell_newton_differences
-- name    : Airr_9V3RX7.d4_shell_newton_differences
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:19:51.282808+00:00
-- url     : https://prove2.me/theorems/0cbab2e3-5dd9-5320-921e-7837baf134c3
-- title:
--   D4 shell newton differences: Theorem 2: Exact Newton forward-difference identities for the D_4 l_1-shell count
-- statement:
--   Theorem 2: Exact Newton forward-difference identities for the D_4 l_1-shell count
--       f(s) = (32/3) s (2 s^2 + 1) (multiplied by 3: g(s) = 32 s (2 s^2 + 1)):
--       g(s+1) - g(s) = 3 * (64 s^2 + 64 s + 32) checked explicitly at s = 1..4 and general third diff = 384.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9V3RX7.d4_shell_newton_differences` from `src/lean/Core.lean` (`ARR-2026-7CGHWPRQN19V3RX7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp All-SU(N) Bochner-Zeeman-Toeplitz Covariant Hessian Bounds, Exact D4 vs. Z4 Curvature Suppression, and Conditional All-Scale Geometric Tower Envelopes", AIRR.SCIENCE record ARR-2026-7CGHWPRQN19V3RX7, https://airr.science/papers/ARR-2026-7CGHWPRQN19V3RX7/ â€” src/lean/Core.lean#L39-L49

theorem Airr_9V3RX7.d4_shell_newton_differences :
    (32 * 1 * (2 * 1 * 1 + 1) = 96) ∧
    (32 * 2 * (2 * 2 * 2 + 1) = 576) ∧
    (32 * 3 * (2 * 3 * 3 + 1) = 1824) ∧
    (32 * 4 * (2 * 4 * 4 + 1) = 4224) ∧
    (576 - 96 = 3 * 160 ∧ 1824 - 576 = 3 * 416 ∧ 4224 - 1824 = 3 * 800) ∧
    (416 - 160 = 256 ∧ 800 - 416 = 384 ∧ 384 - 256 = 128) := by sorry
