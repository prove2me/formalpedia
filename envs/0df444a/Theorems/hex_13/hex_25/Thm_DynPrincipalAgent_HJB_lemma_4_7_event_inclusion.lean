-- Prove2me | Theorems.hex_13.hex_25.Thm_DynPrincipalAgent_HJB_lemma_4_7_event_inclusion
-- name    : DynPrincipalAgent.HJB.lemma_4_7_event_inclusion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:55:13.295236+00:00
-- url     : https://prove2.me/theorems/1325e4dd-f022-548e-a69f-9ad41255eb9b
-- title:
--   Lemma 4.7 (proof): staying above $\underline L^\theta$ forces $B^{\theta,1}_s-B^{\theta,1}_t>-C\delta$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold and fix a type $\theta$. Let $0\le t$, $\delta\ge 0$ with $t+\delta\le T$, and let $x\le \underline L^\theta_t+\delta$. Consider the constant controls $(\eta,Z)\equiv(C_0,1)$ and let $J$ be any process playing the role of the stochastic integral $J_s=\int_0^s dB_r$, so that the forward process (2.14) reads
--   $$
--   X_s = x-\int_t^s\big[f(\theta;r,C_0)+H(\theta;r,1)\big]\,dr+(J_s-J_t).
--   $$
--   Fix a path $\omega$. If the agent's continuation utility stays strictly above the lower barrier on $[t,t+\delta]$, i.e.
--   $$
--   X_s(\omega)-\underline L^\theta_s>0\qquad\text{for all } s\in[t,t+\delta],
--   $$
--   then for all $s\in[t,t+\delta]$
--   $$
--   (J_s-J_t)(\omega)-\int_t^s I^h(\theta;r,1)\,dr \;>\; -(1+\Lambda_1+2\Lambda_0)\,\delta .
--   $$
--   The left-hand side is the increment $B^{\theta,1}_s-B^{\theta,1}_t$ of the Brownian motion under the Girsanov measure $\mathbb P^{\theta,1}$.
--
--   This is the pathwise event inclusion in the proof of Lemma 4.7: the event $\{\inf_{t\le s\le t+\delta}[X_s-\underline L^\theta_s]>0\}$ is contained in $\{\inf_{t\le s\le t+\delta}[B^{\theta,1}_s-B^{\theta,1}_t]>-C\delta\}$, whose $\mathbb P^{\theta,1}$-probability is then bounded by the small-ball estimate for Brownian motion.
--
--   **Formalization Note** The drift integral is taken over $[t,s]$ with the Lebesgue measure, as in `Model.fwd`; the constant is the explicit $C=1+\Lambda_1+2\Lambda_0$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Lemma 4.7, pp. 42-43: "P^{θ,1}(inf_{t≤s≤t+δ}[X_s − L^θ_s] > 0) = P^{θ,1}(inf [x − ∫_t^s (f(θ;r,C0) + H̃(θ;r,1)) dr + B^{θ,1}_s − B^{θ,1}_t − L^θ_s] > 0) ... ≤ P^{θ,1}(inf_{t≤s≤t+δ}[B^{θ,1}_s − B^{θ,1}_t] > −Cδ)".

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_event_inclusion {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} (t : ℝ≥0) (δ x : ℝ)
    (hx : x ≤ M.Lund θ t + δ) (hδT : (t : ℝ) + δ ≤ M.T) (J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hpos : ∀ s : ℝ≥0, t ≤ s → (s : ℝ) ≤ t + δ →
      0 < M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => 1) J s ω - M.Lund θ s) :
    ∀ s : ℝ≥0, t ≤ s → (s : ℝ) ≤ t + δ →
      -((1 + M.Λ₁ + 2 * M.Λ₀) * δ) <
        (J s ω - J t ω) - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1 := by sorry
end DynPrincipalAgent.HJB
