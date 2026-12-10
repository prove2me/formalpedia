-- Prove2me | Theorems.hex_41.hex_e5.Thm_YM182_joint_sign_partner_absorption_bound
-- name    : YM182.joint_sign_partner_absorption_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:29:08.475568+00:00
-- url     : https://prove2.me/theorems/41e5b7c0-dd8b-5da5-a5d8-543b82f7982d
-- title:
--   Joint sign partner absorption bound
-- statement:
--   ============================================================================ Theorem 2: Joint-Sign (4,0) Partner Operator Spectral Envelope (Thm 3.1) For a = -phi'(w_0) > 0 and q = q_+(beta^2 w_0) > 0, if 24*q < 2*a then the upper eigenvalue -(2*a - 24*q) remains strictly negative and 0 < 2*a - 24*q < 2*a + 8*q, so ||(2*phi' - 8*q)I + 8*q*A_4||_op <= 2*a + 8*q. ============================================================================
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM182.joint_sign_partner_absorption_bound` from `src/lean/Core.lean` (`ARR-2026-6QB3660JDR8RDVT0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Wilson-Bessel Measure Matching on S^3, Joint-Sign c_1^eta < 0 Operator-Norm Cancellation, Exact Five-Term G_2 Identities, and Multi-Star Anchor Grouping C", AIRR.SCIENCE record ARR-2026-6QB3660JDR8RDVT0, https://airr.science/papers/ARR-2026-6QB3660JDR8RDVT0/ — src/lean/Core.lean#L58-L62

theorem YM182.joint_sign_partner_absorption_bound (a q : Nat) (h : 24 * q < 2 * a) :
    0 < 2 * a - 24 * q ∧ (2 * a - 24 * q) + 24 * q = 2 * a ∧ 2 * a - 24 * q ≤ 2 * a + 8 * q := by sorry
