-- Prove2me | Theorems.hex_0a.hex_17.Thm_DynPrincipalAgent_HJB_lemma_4_7_concat_quitting_time
-- name    : DynPrincipalAgent.HJB.lemma_4_7_concat_quitting_time
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:32:55.545744+00:00
-- url     : https://prove2.me/theorems/0a1799f8-82b5-5429-bc20-301bd8979e9c
-- title:
--   Lemma 4.7: the quitting time of the corrected contract (4.13)
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, $\delta>0$, $t+\delta\le T$ and $\underline L^\theta_t\le x\le\overline L^\theta_t$. Let $\mathcal X=\mathcal X^{\theta;t,x,C_0,1}$ be the forward value (2.14) of the constant contract $(C_0,1)$, and let $\tau^\delta$ be the first time in $[t,T-\delta]$ at which $\mathcal X$ reaches $\underline L^\theta$ or $\overline L^\theta$ ($T-\delta$ if none). Then there exist an $\mathbb F^t$-optional time $\tau$, a random variable $\xi$ and an integer $N$ such that:
--
--   1. $t\le\tau\le T-\delta$ everywhere, and $\tau=\tau^\delta$ almost surely;
--   2. almost surely, $\xi=\mathcal X_\tau$ and $\underline L^\theta_\tau\le\xi\le\overline L^\theta_\tau$;
--   3. for every $n\ge N$ the contract
--   $$
--   (\eta,Z)=\mathbf 1_{[t,\tau]}(C_0,1)+\mathbf 1_{(\tau,T]}\big(\eta^{\theta;\tau,\xi,n},0\big)
--   $$
--   belongs to $\mathcal A^\theta_{t,x}$, where $\eta^{\theta;\tau,\xi,n}$ is the contract (3.6) of Lemma 3.4 started at $(\tau,\xi)$;
--   4. for every $n\ge N$ and every continuous version $J$ of its stochastic integral with $(\eta,Z,J)$ admissible, the agent's quitting time (3.9) satisfies, almost surely,
--   $$
--   \tau^{\theta;t,x,\eta,Z}=\begin{cases}\tau,&\text{if }\mathcal X_\tau\le\underline L^\theta_\tau\ (\text{the lower barrier was reached}),\\ T,&\text{otherwise.}\end{cases}
--   $$
--
--   This is the description of the quitting time of the contract (4.13) used in the proof of Lemma 4.7. If the agent's value reaches $\underline L^\theta$ before $T-\delta$, the agent quits there. Otherwise the deterministic contract (3.6) keeps the agent's value strictly above $\underline L^\theta$ until $T$ (Lemma 3.4 (ii)). The stopping time is corrected to stop also at the upper barrier $\overline L^\theta$, which is needed for admissibility after the switch.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Lemma 4.7 (p. 21) and its proof in the Appendix (p. 49); (4.13); Lemma 3.4 (ii), (3.6); (3.9).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem lemma_4_7_concat_quitting_time {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) {t δ : ℝ≥0} (hδ : 0 < δ)
    (htδ : t + δ ≤ M.T) {x : ℝ} (hx1 : M.Lund θ t ≤ x) (hx2 : x ≤ M.Lbar θ t) :
    ∃ τ : Ω → ℝ≥0, (∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) ∧
      (∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T - δ) ∧
      (τ =ᵐ[S.P] hittingBtwn (fun s ω => min
          (M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω - M.Lund θ s)
          (M.Lbar θ s - M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω))
          (Iic 0) t (M.T - δ)) ∧
      ∃ ξ : Ω → ℝ, (∀ᵐ ω ∂S.P,
          ξ ω = M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) (τ ω) ω ∧
          M.Lund θ (τ ω) ≤ ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω)) ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          M.InA S θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) ∧
          ∀ J : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J →
          ∀ᵐ ω ∂S.P, M.hitTime θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω =
            if ξ ω ≤ M.Lund θ (τ ω) then τ ω else M.T := by sorry
end DynPrincipalAgent.HJB
