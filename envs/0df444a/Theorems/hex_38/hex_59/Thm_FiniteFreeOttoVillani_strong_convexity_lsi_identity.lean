-- Prove2me | Theorems.hex_38.hex_59.Thm_FiniteFreeOttoVillani_strong_convexity_lsi_identity
-- name    : FiniteFreeOttoVillani.strong_convexity_lsi_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:55:59.099007+00:00
-- url     : https://prove2.me/theorems/38590c20-33f2-53c6-9c22-a8093af7953b
-- title:
--   Strong convexity lsi identity: (1) Exact completion-of-the-square identity yielding the Log-Sobolev (PL) inequality
-- statement:
--   (1) Exact completion-of-the-square identity yielding the Log-Sobolev (PL) inequality
--       2 * kappa * dF <= g^2 from kappa-strong convexity:
--       if 2 * dF <= 2 * g * w - kappa * w^2, then 2 * kappa * dF <= g^2 - (kappa * w - g)^2 <= g^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.strong_convexity_lsi_identity` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L32-L47

theorem FiniteFreeOttoVillani.strong_convexity_lsi_identity (kappa g w : Int) :
    g * g - (kappa * w - g) * (kappa * w - g) = kappa * (2 * g * w - kappa * (w * w)) := by sorry
