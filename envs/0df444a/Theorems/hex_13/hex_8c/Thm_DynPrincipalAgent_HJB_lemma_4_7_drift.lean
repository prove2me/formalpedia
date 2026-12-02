-- Prove2me | Theorems.hex_13.hex_8c.Thm_DynPrincipalAgent_HJB_lemma_4_7_drift
-- name    : DynPrincipalAgent.HJB.lemma_4_7_drift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:31:26.43441+00:00
-- url     : https://prove2.me/theorems/138c4b4d-b5f7-53f6-9f8f-7a507699cb19
-- title:
--   Lemma 4.7 (proof): $x-\int_t^s[f(C_0)+\tilde H(1)]\,dr-\underline L_s\le C\delta$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, let $\theta$ be a type, and let $0\le t\le s\le t+\delta$ with $s\le T$. If $x\le\underline L^\theta_t+\delta$, then
--   $$x-\int_t^s\Big[f(\theta;r,C_0)+\tilde H(\theta;r,1)\Big]dr-\underline L^\theta_s\le\big(1+\Lambda_1+2\Lambda_0\big)\,\delta ,$$
--   where $\underline L^\theta=R^\theta-c^\theta$ is the lower barrier (3.1) and $\tilde H(\theta;r,z)=-h(\theta;r,I^h(\theta;r,z))$ as in (2.11).
--
--   This is the deterministic estimate in the proof of Lemma 4.7. There one has
--   $$X^{\theta;t,x,C_0,1}_s=x-\int_t^s\big[f(\theta;r,C_0)+\tilde H(\theta;r,1)\big]dr+\big(B^{\theta,1}_s-B^{\theta,1}_t\big).$$
--   The estimate shows that the agent quits before $t+\delta$ unless the Brownian increment stays above $-C\delta$. The two ingredients are
--   $$-\int_t^s\big[f(\theta;r,C_0)+\tilde H(\theta;r,1)\big]dr\le C\delta\qquad\text{and}\qquad x-\underline L^\theta_s\le\delta+\Lambda_1\delta .$$
--
--   **Formalization Note** The integral is the interval integral; no integrability hypothesis is needed, since a non-integrable integrand has integral $0$, which satisfies the bound.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Appendix, proof of Lemma 4.7, p. 42 ("−∫_t^s [f(θ; r, C0) + H̃(θ; r, 1)] dr ≤ Cδ, x − L^θ_s = x − L^θ_t + L^θ_t − L^θ_s ≤ δ + Λ1δ"); Lemma 4.7 statement p. 21.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_drift {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (h31 : M.A31) (θ : Θ)
    {t s δ x : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (hsδ : s ≤ t + δ) (hsT : s ≤ M.T)
    (hx : x ≤ M.Lund θ t + δ) :
    x - (∫ r in t..s, (M.f θ r M.C₀ + M.Htil θ r 1)) - M.Lund θ s ≤
      (1 + M.Λ₁ + 2 * M.Λ₀) * δ := by sorry
end DynPrincipalAgent.HJB
