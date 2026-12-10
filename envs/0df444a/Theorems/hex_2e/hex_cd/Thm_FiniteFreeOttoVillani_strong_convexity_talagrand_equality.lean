-- Prove2me | Theorems.hex_2e.hex_cd.Thm_FiniteFreeOttoVillani_strong_convexity_talagrand_equality
-- name    : FiniteFreeOttoVillani.strong_convexity_talagrand_equality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:54:41.529815+00:00
-- url     : https://prove2.me/theorems/2ecd37e1-bb7b-5f25-a0b7-534ff05c2c35
-- title:
--   Strong convexity talagrand equality: (3) Constructive Talagrand T_2 inequality from kappa-strong convexity at equilibrium (grad = 0):
-- statement:
--   (3) Constructive Talagrand T_2 inequality from kappa-strong convexity at equilibrium (grad = 0):
--       if 2 * dF >= kappa * w^2, then kappa * w^2 <= 2 * dF (with equality iff w = 0 when kappa > 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.strong_convexity_talagrand_equality` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L63-L69

theorem FiniteFreeOttoVillani.strong_convexity_talagrand_equality (kappa w : Int) (hk : 0 < kappa)
    (hz : kappa * (w * w) = 0) : w = 0 := by sorry
