-- Prove2me | Theorems.hex_32.hex_e7.Thm_StructEstMDP_FiniteTime_bias_48
-- name    : StructEstMDP.FiniteTime.bias_48
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:26:14.806182+00:00
-- url     : https://prove2.me/theorems/32e70cf1-3932-5aba-a588-6722153d5edd
-- title:
--   Bias bound (48): $\|m(\pi_\theta)-m(\mathrm{softmax}\,\widehat Q)\|\le 2L_qC_d\sqrt{|S||A|}(\varepsilon+\|Q_\theta-Q\|_\infty)$
-- statement:
--   Let $\mathcal S,\mathcal A$ be finite nonempty sets, $P$ a transition kernel, $\rho$ an initial distribution, $0\le\gamma<1$, and let the reward $r(s,a;\theta)$ satisfy Assumption 3 with $\|\nabla_\theta r\|\le L_r$; put $L_q=L_r/(1-\gamma)$. For a policy $\pi$ write
--   $$m(\pi;\theta)=\mathbb E_{\tau\sim\pi}\Big[\sum_{t\ge0}\gamma^t\nabla_\theta r(s_t,a_t;\theta)\Big],\qquad s_0\sim\rho,$$
--   for the expected discounted reward gradient along trajectories of $\pi$.
--
--   Suppose $C_d>0$ is a constant as in Lemma 5, so that $\|d_w-d_{w'}\|_{TV}\le C_d\|w-w'\|$ for the visitation measures of softmax policies (Frobenius norm). Let $\widehat Q,Q:\mathcal S\times\mathcal A\to\mathbb R$ with $\|\widehat Q-Q\|_\infty\le\varepsilon$. Then, with $\pi_\theta=\mathrm{softmax}(Q_\theta)$ the soft-optimal policy,
--   $$\big\|m(\pi_\theta;\theta)-m(\mathrm{softmax}(\widehat Q);\theta)\big\|\le 2L_qC_d\sqrt{|\mathcal S||\mathcal A|}\,\big(\varepsilon+\|Q_\theta-Q\|_\infty\big).$$
--
--   This is the bias bound (48), stated pathwise: applied with $\widehat Q=\widehat Q_k$, $Q=Q_k$ and $\theta=\theta_k$, it bounds the bias of the stochastic gradient $g_k$ of Algorithm 1, whose agent trajectories are sampled from $\pi_{k+1}=\mathrm{softmax}(\widehat Q_k)$ instead of $\pi_{\theta_k}$, by the policy-evaluation error and the tracking error.
-- source:
--   Zeng, Hong, Garcia, arXiv:2210.01282v3, p. 23, display (48), steps (i)-(iv)

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting

open FoundationsML.ReinforcementLearning MeasureTheory

namespace StructEstMDP.FiniteTime

/-- The bias bound (48), p. 23, pathwise: for every constant `C_d` of Lemma 5, if
`‖Q̂ − Q‖_∞ ≤ ε` then the expected discounted reward gradients under `π_θ = softmax(Q_θ)` and
under `softmax(Q̂)` differ by at most `2 L_q C_d √(|S|·|A|) (ε + ‖Q_θ − Q‖_∞)`,
`L_q = L_r/(1−γ)`. -/
theorem bias_48 {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hρ : IsDist ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Lr Lg : ℝ)
    (h3 : Assumption3 r Lr Lg)
    (Cd : ℝ) (hCd0 : 0 < Cd)
    (hCd : ∀ w w' : S → A → ℝ,
      tvDist (visitation P γ ρ (softmax w)) (visitation P γ ρ (softmax w')) ≤
        Cd * frobNorm (w - w'))
    (θ : EuclideanSpace ℝ (Fin p)) (Qhat Q : S → A → ℝ) (ε : ℝ)
    (hQ : supNorm (Qhat - Q) ≤ ε) :
    ‖polMean P γ ρ (optPolicy P γ r θ) (fun x => gradient (r x.1 x.2) θ) -
        polMean P γ ρ (softmax Qhat) (fun x => gradient (r x.1 x.2) θ)‖ ≤
      2 * (Lr / (1 - γ)) * Cd * Real.sqrt (Fintype.card S * Fintype.card A) *
        (ε + supNorm (optQ P γ r θ - Q)) := by sorry

end StructEstMDP.FiniteTime
