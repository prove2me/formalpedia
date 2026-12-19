-- Prove2me | Theorems.hex_13.hex_58.Thm_DynThreshRD_limit_covariance_posSemidef
-- name    : DynThreshRD.limit_covariance_posSemidef
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:21:16.766028+00:00
-- url     : https://prove2.me/theorems/1358bc5d-1748-578e-8989-c97c8bb334ee
-- title:
--   Positive semidefiniteness of the limiting covariance matrix in (B.14)
-- statement:
--   Under the hypotheses of Theorem 5, let $V_{GH}$ denote the weighted residual cross-moments in (14), for responses $G,H\in\{Y,A\}$. The matrix
--   $$S=\begin{pmatrix}V_{YY}&V_{YA}\\V_{YA}&V_{AA}\end{pmatrix}$$
--   is positive semidefinite. Thus it is an admissible covariance matrix for the bivariate normal law in (B.14), including when the limit law is degenerate.
-- source:
--   Ghosh and Wager, https://arxiv.org/pdf/2512.15244v2, (14), p. 10, and Appendix B.5, (B.14), p. 33.

import Definitions.hex_04.hex_0a.Def_DynThreshRD_Conditions_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace DynThreshRD
theorem limit_covariance_posSemidef (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions_v2 M T γ c f K h Tn) :
    (!![VGH M T γ c f K .Y .Y, VGH M T γ c f K .Y .A;
         VGH M T γ c f K .Y .A, VGH M T γ c f K .A .A] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by sorry
end DynThreshRD
