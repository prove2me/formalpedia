-- Prove2me | Theorems.hex_1e.hex_3c.Thm_DynThreshRD_influence_covariance_limit
-- name    : DynThreshRD.influence_covariance_limit
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T23:29:22.686069+00:00
-- url     : https://prove2.me/theorems/1e3c2dd0-b04f-597b-ba5c-81423a9c63eb
-- title:
--   Covariance convergence for the two unit influence functions
-- statement:
--   Under the corrected hypotheses of Theorem 5, let $\psi^G_n$ be the single-trajectory influence function for the discounted response $G\in\{Y,A\}$ in Lemma C.6. For all sufficiently large $n$ the two influence functions are square-integrable. For each pair of responses,
--   $$E_{\pi_c}[\psi_n^G\psi_n^H]\longrightarrow V_{GH},$$
--   where $V_{GH}$ is the weighted residual cross-moment in (14). These limits specify the covariance of the Gaussian vector in Lemma C.7.
-- source:
--   Ghosh and Wager, https://arxiv.org/pdf/2512.15244v2, proof of Lemma C.7, (C.43)–(C.49), concluding cross-moment limit just before the Lindeberg calculation on p. 60.

import Definitions.hex_04.hex_0a.Def_DynThreshRD_Conditions_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

open scoped Topology

namespace DynThreshRD
theorem influence_covariance_limit (M : Model) (T : ℕ∞) (γ c : ℝ)
    (f : (t : ℕ) → PHist t → ℝ → ℝ) (K : ℝ → ℝ) (h : ℕ → ℝ) (Tn : ℕ → ℕ)
    (hcond : Thm5Conditions_v2 M T γ c f K h Tn) :
    (∀ᶠ n in atTop, ∀ R : Resp, MemLp (psiN M γ c K (h n) (Tn n) R) 2 (law M c)) ∧
    ∀ G H : Resp, Tendsto (fun n => ∫ ω,
      psiN M γ c K (h n) (Tn n) G ω * psiN M γ c K (h n) (Tn n) H ω ∂(law M c))
        atTop (𝓝 (VGH M T γ c f K G H)) := by sorry
end DynThreshRD
