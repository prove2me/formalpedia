-- Prove2me | Theorems.hex_1b.hex_f9.Thm_StructEstMDP_FiniteTime_trackingError_integrable
-- name    : StructEstMDP.FiniteTime.trackingError_integrable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:52:29.554834+00:00
-- url     : https://prove2.me/theorems/1bf9115a-9fdd-5deb-8239-b4b42c06c2b3
-- title:
--   Integrability of the tracking error $\|Q_{\theta_k}-Q_k\|_\infty$
-- statement:
--   Consider a run of Algorithm 1 (ML-IRL) of Zeng, Hong and Garcia on a probability space $(\Omega,\mathcal F,\Pr)$ with filtration $(\mathcal F_k)_{k\ge0}$: reward iterates $\theta_k$, policies $\pi_k$, Q-estimates $\widehat Q_k$ and sampled trajectories, with $\pi_{k+1}=\mathrm{softmax}(\widehat Q_k)$ and $\theta_k$, $\widehat Q_k$ adapted to $\mathcal F_k$. Let $\mathcal S,\mathcal A$ be finite, $P$ a transition kernel, $0\le\gamma<1$, and let the reward $r(s,a;\theta)$ satisfy Assumption 1 ($0\le r\le C_r$) and Assumption 3 ($r(s,a;\cdot)$ differentiable with bounded, Lipschitz gradient).
--
--   Write $Q_k$ for the soft Q-function of the pair $(\theta_k,\pi_k)$ and $Q_{\theta_k}$ for the soft-optimal Q-function, the fixed point of the soft-Bellman operator $\Lambda_{\theta_k}$. Then for every $k\ge0$ and every finite measure $\Pr$ on $\Omega$, the tracking error
--   $$\omega\;\longmapsto\;\|Q_{\theta_k(\omega)}-Q_k(\omega)\|_\infty=\max_{s\in\mathcal S,\,a\in\mathcal A}\big|Q_{\theta_k(\omega)}(s,a)-Q_k(\omega)(s,a)\big|$$
--   is an integrable random variable.
--
--   This is the well-posedness fact behind the expectations $\mathbb E\big[\|Q_{\theta_k}-Q_k\|_\infty\big]$ that appear in the bias bound (48) and in the averaged gradient bound on p. 24 of the proof of Theorem 1: the tracking error is a bounded measurable function of the run.
--
--   **Formalization Note** Measurability is with respect to the ambient $\sigma$-algebra of $\Omega$; the run structure `IsMLIRLRun` provides adaptedness of $\theta_k$ and $\widehat Q_k$, and $\pi_0$ is a fixed policy.
-- source:
--   Zeng, Hong, Garcia, Structural Estimation of Markov Decision Processes in High-Dimensional State Space with Finite-Time Guarantees, arXiv:2210.01282v3, pp. 23-24, the expectations E[||Q_{theta_k} - Q_k||_inf] in (48) and in the display on p. 24

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting

open FoundationsML.ReinforcementLearning MeasureTheory

namespace StructEstMDP.FiniteTime

/-- The tracking error `‖Q_{θ_k} − Q_k‖_∞` of a run of Algorithm 1 is an integrable random
variable, so that the expectations `E[‖Q_{θ_k} − Q_k‖_∞]` of (48) and of the display on p. 24
are expectations of bounded measurable functions. -/
theorem trackingError_integrable {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Cr Lr Lg : ℝ)
    (h1 : Assumption1 r Cr) (h3 : Assumption3 r Lr Lg)
    {m : ℕ} (D : Fin m → Traj S A)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (Pr : Measure Ω) [IsFiniteMeasure Pr]
    (ℱ : Filtration ℕ mΩ)
    (α ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (π₀ : S → A → ℝ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (π Qhat : ℕ → Ω → S → A → ℝ)
    (τE τA : ℕ → Ω → Traj S A)
    (hrun : IsMLIRLRun P γ ρ r D Pr ℱ α ε θ₀ π₀ θ π Qhat τE τA)
    (k : ℕ) :
    Integrable (fun ω => supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω))) Pr := by sorry

end StructEstMDP.FiniteTime
