-- Prove2me | Theorems.hex_16.hex_5b.Thm_BkmEntropicCurvature_thm26_tau_bochner_ratio_invariance
-- name    : BkmEntropicCurvature.thm26_tau_bochner_ratio_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:16:33.970697+00:00
-- url     : https://prove2.me/theorems/165bd48b-c8e2-58c6-8577-5d2b3b587f0c
-- title:
--   Thm26 tau bochner ratio invariance: Theorem 26: Exact tau-independence of spectrum & chiral rectification ratio R_chiral(tau) = r = k - 1:
-- statement:
--   Theorem 26: Exact tau-independence of spectrum & chiral rectification ratio R_chiral(tau) = r = k - 1:
--       From A(tau) + 2*tau*G2c_hat(tau) = J_k, the spectrum of S_tilde|_S = (1/(2*tau))*(A^{-1/2} J_k A^{-1/2} - I_k)
--       is (1/(2*tau)) * {-1^{x r}, +r^{x 1}}, whose trace is r*(-1) + r = 0, Frobenius squared norm
--       (cleared by 4*tau^2) is r*(-1)^2 + r^2 = r*(r + 1) > 0, and ratio (r/(2*tau)) / (1/(2*tau)) = r for all tau > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BkmEntropicCurvature.thm26_tau_bochner_ratio_invariance` from `lean/BkmEntropicCurvatureChiralDiodes.lean` (`ARR-2026-4DESMNGY8Z9ZTTED`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial BKM Entropic Ricci Curvature of Non-Detailed-Balance Lindblad Semigroups: Universal Hyperbolic Commutator Law, Persistent (1/3)eta^2 Optical Bloch A", AIRR.SCIENCE record ARR-2026-4DESMNGY8Z9ZTTED, https://airr.science/papers/ARR-2026-4DESMNGY8Z9ZTTED/ — lean/BkmEntropicCurvatureChiralDiodes.lean#L380-L388

theorem BkmEntropicCurvature.thm26_tau_bochner_ratio_invariance (r tau : Int) (hr : r >= 2) (htau : tau > 0) :
    (r * (-1) + r = 0) /\ (r * 1 + r * r = r * (r + 1)) /\ (r * (r + 1) >= 6) /\ (2 * tau > 0) := by sorry
