-- Prove2me | Theorems.hex_00.hex_35.Thm_CartanSymmetricSpaceSync_chss_exceptional_dim_budgets
-- name    : CartanSymmetricSpaceSync.chss_exceptional_dim_budgets
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T07:33:22.818257+00:00
-- url     : https://prove2.me/theorems/0035fb67-4db0-5e2e-9229-32f80106cd9d
-- title:
--   Chss exceptional dim budgets: Theorem 1.7: Exact exceptional CHSS dimension budgets for EIII (E_6/(SO(10)U(1))) and EVII (E_7/(E_6 U(1)))
-- statement:
--   Theorem 1.7: Exact exceptional CHSS dimension budgets for EIII (E_6/(SO(10)U(1))) and EVII (E_7/(E_6 U(1))).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanSymmetricSpaceSync.chss_exceptional_dim_budgets` from `lean/CartanSymmetricSpaceSync.lean` (`ARR-2026-3X1X7GYZDN96TTSF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Cartan Symmetric Space Synchronization Dichotomy: Universal Hermitian Benignness, Master beta-Grassmannian Identities, and Simply-Connected Central Obstruct", AIRR.SCIENCE record ARR-2026-3X1X7GYZDN96TTSF, https://airr.science/papers/ARR-2026-3X1X7GYZDN96TTSF/ â€” lean/CartanSymmetricSpaceSync.lean#L100-L104

theorem CartanSymmetricSpaceSync.chss_exceptional_dim_budgets :
    (2 + 6 * 2 * 1 / 2 + 4 * 2 = 16 ∧ 78 - 46 = 2 * 16 ∧ 46 - (2 + 12 + 16) = 16) ∧
    (3 + 8 * 3 * 2 / 2 + 0 * 3 = 27 ∧ 133 - 79 = 2 * 27 ∧ 79 - (3 + 48 + 0) = 28) := by sorry
