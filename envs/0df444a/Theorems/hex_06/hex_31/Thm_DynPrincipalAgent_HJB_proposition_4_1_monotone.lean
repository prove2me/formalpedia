-- Prove2me | Theorems.hex_06.hex_31.Thm_DynPrincipalAgent_HJB_proposition_4_1_monotone
-- name    : DynPrincipalAgent.HJB.proposition_4_1_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:54:34.248978+00:00
-- url     : https://prove2.me/theorems/0631e33d-7a79-588a-950a-26a5c3932aaa
-- title:
--   Proposition 4.1: $u_1(\theta;t,\cdot)$ is decreasing on $(\underline L^\theta_t,\overline L^\theta_t]$
-- statement:
--   **Proposition 4.1 (monotonicity).** Let Assumptions 2.2 and 3.1 hold and fix a type $\theta$. For a new-hire value $g$, let
--   $$
--   u_g(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\theta,Z}\Big[\int_t^{\tau}\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds+g(\tau)\mathbf 1_{\{\tau<T\}}\Big],\qquad \tau=\tau^{\theta;t,x,\eta,Z},
--   $$
--   be the principal's value when the agent may quit once, at the first time his forward utility reaches the lower barrier $\underline L^\theta$, and is then replaced at value $g$. With $g=\bar u_0$ this is $u_1(\theta;t,x)$ of (3.9). Assume that
--
--   1. $g$ is Borel measurable and bounded, $|g|\le K$;
--   2. $0\le t<T$ and $\underline L^\theta_t<x<x+\delta\le\overline L^\theta_t$ (so $\delta>0$);
--   3. the value set of $u_g(\theta;t,x+\delta)$ is nonempty and that of $u_g(\theta;t,x)$ is bounded above.
--
--   Then
--   $$
--   u_g(\theta;t,x+\delta)\ \le\ u_g(\theta;t,x).
--   $$
--
--   That is, $u_1(\theta;t,\cdot)$ is decreasing on $(\underline L^\theta_t,\overline L^\theta_t]$. Promising the agent more utility can only lower the principal's value. Combined with Proposition 3.8 this gives $V^P_1(\theta;t)=u_1(\theta;t,R^\theta_t)$ (4.1).
--
--   **Formalization Note** $u_g$ is `Model.uWith` (the supremum of `valSetWith`). Hypothesis 3 excludes the convention $\sup\emptyset=0$. The statement is for a general bounded measurable $g$, since the measurability of $\bar u_0$ (Lemma 3.6) is a separate result.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Proposition 4.1, p. 17 ("For any θ ∈ Θ and t < T, the value function u1(θ; t, x) is decreasing in x ∈ (L_t, Lbar_t]"), proof pp. 19-21; u1 from (3.9), p. 16.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem proposition_4_1_monotone {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (g : ℝ → ℝ) (hgm : Measurable g) (K : ℝ) (hK : ∀ s, |g s| ≤ K)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t < M.T) (x δ : ℝ) (hx : M.Lund θ t < x) (hδ : 0 < δ)
    (hxδ : x + δ ≤ M.Lbar θ t)
    (hne : (M.valSetWith S g θ t.toNNReal (x + δ)).Nonempty)
    (hbdd : BddAbove (M.valSetWith S g θ t.toNNReal x)) :
    M.uWith S g θ t (x + δ) ≤ M.uWith S g θ t x := by sorry
end DynPrincipalAgent.HJB
