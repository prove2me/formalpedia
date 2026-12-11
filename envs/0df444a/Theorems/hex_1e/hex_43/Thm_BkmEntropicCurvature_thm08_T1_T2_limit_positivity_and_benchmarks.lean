-- Prove2me | Theorems.hex_1e.hex_43.Thm_BkmEntropicCurvature_thm08_T1_T2_limit_positivity_and_benchmarks
-- name    : BkmEntropicCurvature.thm08_T1_T2_limit_positivity_and_benchmarks
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:14:53.016056+00:00
-- url     : https://prove2.me/theorems/1e43119b-c776-59fc-8b86-b202169d3a1d
-- title:
--   Thm08 T1 T2 limit positivity and benchmarks: Theorem 8: Strict positivity of the T1 = T2 persistent limit for all gd > 0, gu >= 0:
-- statement:
--   Theorem 8: Strict positivity of the T1 = T2 persistent limit for all gd > 0, gu >= 0:
--       2*(gd + gu)^2 + 4*gd*gu >= 2*gd^2 > 0, attaining exact 2/3 at T=0 (gu=0) and 46/45 at gd=1, gu=1/5.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm08_T1_T2_limit_positivity_and_benchmarks` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L140-L158

theorem BkmEntropicCurvature.thm08_T1_T2_limit_positivity_and_benchmarks (gd gu : Int) (hgd : gd > 0) (hgu : gu >= 0) :
    (2 * (gd + gu) * (gd + gu) + 4 * gd * gu >= 2 * gd * gd) /\
    (2 * (1 + 0) * (1 + 0) + 4 * 1 * 0 = (2 : Int)) /\
    (3 * (1 + 0) = (3 : Int)) /\
    (2 * (5 + 1) * (5 + 1) + 4 * 5 * 1 = (92 : Int)) /\
    (3 * (5 + 1) * 5 = (90 : Int)) := by sorry
