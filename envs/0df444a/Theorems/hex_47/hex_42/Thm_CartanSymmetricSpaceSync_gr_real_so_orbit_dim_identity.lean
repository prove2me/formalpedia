-- Prove2me | Theorems.hex_47.hex_42.Thm_CartanSymmetricSpaceSync_gr_real_so_orbit_dim_identity
-- name    : CartanSymmetricSpaceSync.gr_real_so_orbit_dim_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:33:57.570022+00:00
-- url     : https://prove2.me/theorems/474236bc-ba70-5329-99d9-c2328aa57e7e
-- title:
--   Gr real so orbit dim identity: Theorem 3.1: Exact global SO(d)-orbit dimension identity for the twisted C_n loop in Gr_R(r, d)
-- statement:
--   Theorem 3.1: Exact global SO(d)-orbit dimension identity for the twisted C_n loop in Gr_R(r, d).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanSymmetricSpaceSync.gr_real_so_orbit_dim_identity` from `lean/CartanSymmetricSpaceSync.lean` (`ARR-2026-3X1X7GYZDN96TTSF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Cartan Symmetric Space Synchronization Dichotomy: Universal Hermitian Benignness, Master beta-Grassmannian Identities, and Simply-Connected Central Obstruct", AIRR.SCIENCE record ARR-2026-3X1X7GYZDN96TTSF, https://airr.science/papers/ARR-2026-3X1X7GYZDN96TTSF/ â€” lean/CartanSymmetricSpaceSync.lean#L188-L211

theorem CartanSymmetricSpaceSync.gr_real_so_orbit_dim_identity (r d : Int) :
    2 * (1 + 2 * (d - 2) + (r - 1) * (d - r - 1)) =
    d * (d - 1) - (r - 1) * (r - 2) - (d - r - 1) * (d - r - 2) := by sorry
