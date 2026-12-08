-- Prove2me | Theorems.hex_16.hex_bf.Thm_DynPrincipalAgent_HJB_remark_3_5
-- name    : DynPrincipalAgent.HJB.remark_3_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:53:07.45933+00:00
-- url     : https://prove2.me/theorems/16bf872e-d7a4-5e28-bd92-3b3e959b6166
-- title:
--   Remark 3.5: random version of Lemma 3.4
-- statement:
--   This is Remark 3.5, the random version of Lemma 3.4. Let Assumption 2.2 hold, $t<T$, and $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with $J$ a continuous version of $\int Z\,dB$ and continuation value $\mathcal X=\mathcal X^{\theta;t,x,\eta,Z}$ of (2.14). Let $\delta\ge0$, $D\in\mathbb R$, and let $\tau\ge t$ be an $\mathbb F^t$-stopping time with $\tau\le T-\delta$ such that, almost surely,
--   $$
--   \overline L^\theta_\tau-D\le\mathcal X_\tau\le\overline L^\theta_\tau .
--   $$
--   Then there is a version $\xi$ of $\mathcal X_\tau$ ($\xi=\mathcal X_\tau$ a.s.) with the following property. For every integer $n\ge1$ with $D\le n\delta$, the concatenated contract
--   $$
--   (\tilde\eta,\tilde Z)=(\eta,Z)\,\mathbf 1_{[t,\tau]}+\big(\eta^{\theta;\tau,\xi},0\big)\,\mathbf 1_{(\tau,T]}
--   $$
--   belongs to $\mathcal A^\theta_{t,x}$. Here $\eta^{\theta;\tau,\xi}=\eta^n$ is the deterministic contract (3.6) of Lemma 3.4 started at time $\tau$ from $\xi$:
--   $$
--   \eta^n_s=I^f\big(\theta;s,f(\theta;s,C_0)-n\big)\mathbf 1_{[\tau,\tau+\varepsilon_n)}(s)+C_0\mathbf 1_{[\tau+\varepsilon_n,T]}(s),\qquad\varepsilon_n=\frac{\overline L^\theta_\tau-\xi}{n}.
--   $$
--   The stopped integral $J'_s=J_{\tau\wedge((s\vee t)\wedge T)}-J_t$ is a continuous version of $\int\tilde Z\,dB$.
--
--   In the paper $\tau\le\tau^{\theta;t,\eta}\wedge T_\delta$, so $\mathcal X_\tau\in[\underline L^\theta_\tau,\overline L^\theta_\tau]$ and one may take $D=\sup_s(\overline L^\theta_s-\underline L^\theta_s)$. Remark 3.5 is used in Lemma 4.7, in Proposition 4.2, and in Section 5 to continue an arbitrary contract after a stopping time.
--
--   **Formalization Note.** The switch is at $\{s\le\tau\}$ rather than $[t,\tau)$, a single-time change that affects no integral. Beyond $T$ the payment is set to $C_0$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, p. 14, Remark 3.5 (random version of Lemma 3.4, construction (3.6)).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem remark_3_5 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (S : Setting Ω) {t : ℝ≥0} (htT : t < M.T) {x : ℝ}
    {η Z J : ℝ≥0 → Ω → ℝ} (hA : M.InAWith S θ t x η Z J) {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω ≤ s}) (hτt : ∀ ω, t ≤ τ ω)
    {δ D : ℝ} (hδ : 0 ≤ δ) (hτδ : ∀ ω, (τ ω : ℝ) + δ ≤ M.T)
    (hX : ∀ᵐ ω ∂S.P, M.Lbar θ (τ ω) - D ≤ M.fwd θ t x η Z J (τ ω) ω ∧
      M.fwd θ t x η Z J (τ ω) ω ≤ M.Lbar θ (τ ω)) :
    ∃ ξ : Ω → ℝ, (∀ᵐ ω ∂S.P, ξ ω = M.fwd θ t x η Z J (τ ω) ω) ∧
      ∀ n : ℕ, 0 < n → D ≤ n * δ →
        ∃ J', M.InAWith S θ t x
            (fun s ω => if s ≤ τ ω then η s ω else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then Z s ω else 0) J' ∧
          ∀ᵐ ω ∂S.P, ∀ s, J' s ω = J (min (τ ω) (min (max s t) M.T)) ω - J t ω := by sorry
end DynPrincipalAgent.HJB
