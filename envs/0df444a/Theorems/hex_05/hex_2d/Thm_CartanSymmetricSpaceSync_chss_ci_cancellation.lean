-- Prove2me | Theorems.hex_05.hex_2d.Thm_CartanSymmetricSpaceSync_chss_ci_cancellation
-- name    : CartanSymmetricSpaceSync.chss_ci_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:33:04.857212+00:00
-- url     : https://prove2.me/theorems/052d0a1c-2c5b-5448-9e9a-267c587f836d
-- title:
--   Chss ci cancellation: Theorem 1.4: Exact Type CI (Sp(d)/U(d)) linear-term cancellation identity (dual sign to DIII)
-- statement:
--   Theorem 1.4: Exact Type CI (Sp(d)/U(d)) linear-term cancellation identity (dual sign to DIII).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanSymmetricSpaceSync.chss_ci_cancellation` from `lean/CartanSymmetricSpaceSync.lean` (`ARR-2026-3X1X7GYZDN96TTSF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Cartan Symmetric Space Synchronization Dichotomy: Universal Hermitian Benignness, Master beta-Grassmannian Identities, and Simply-Connected Central Obstruct", AIRR.SCIENCE record ARR-2026-3X1X7GYZDN96TTSF, https://airr.science/papers/ARR-2026-3X1X7GYZDN96TTSF/ â€” lean/CartanSymmetricSpaceSync.lean#L75-L78

theorem CartanSymmetricSpaceSync.chss_ci_cancellation (S Q P : Int) (hP : 2 * P = S * S - Q) :
    4 * (S * S) + 4 * S - 4 * (S - Q) = 8 * Q + 8 * P := by sorry
