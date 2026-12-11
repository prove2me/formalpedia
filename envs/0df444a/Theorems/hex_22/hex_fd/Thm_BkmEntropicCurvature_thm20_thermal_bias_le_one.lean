-- Prove2me | Theorems.hex_22.hex_fd.Thm_BkmEntropicCurvature_thm20_thermal_bias_le_one
-- name    : BkmEntropicCurvature.thm20_thermal_bias_le_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:15:57.623361+00:00
-- url     : https://prove2.me/theorems/22fd4bd3-f309-5573-b45d-eee1222482e9
-- title:
--   Thm20 thermal bias le one: Theorem 20: Exact general-(gd, gu) NESS purity upper bound r^2 <= r_max^2:
-- statement:
--   Theorem 20: Exact general-(gd, gu) NESS purity upper bound r^2 <= r_max^2:
--       Since 0 <= eta = (gd - gu)/(gd + gu) <= 1 for gd >= gu >= 0,
--       (gd - gu)^2 <= (gd + gu)^2 (difference = 4*gd*gu >= 0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm20_thermal_bias_le_one` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L310-L317

theorem BkmEntropicCurvature.thm20_thermal_bias_le_one (gd gu : Int) (hgd : gd >= 0) (hgu : gu >= 0) :
    (gd + gu) * (gd + gu) - (gd - gu) * (gd - gu) >= 0 := by sorry
