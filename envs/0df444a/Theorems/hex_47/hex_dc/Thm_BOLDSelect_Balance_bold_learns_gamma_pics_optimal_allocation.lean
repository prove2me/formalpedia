-- Prove2me | Theorems.hex_47.hex_dc.Thm_BOLDSelect_Balance_bold_learns_gamma_pics_optimal_allocation
-- name    : BOLDSelect.Balance.bold_learns_gamma_pics_optimal_allocation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:42:28.448383+00:00
-- url     : https://prove2.me/theorems/47dc8cb0-d235-54f6-8b3c-db3eee07e165
-- title:
--   Gamma: BOLD learns the allocation with the fastest PICS decay rate (1)
-- statement:
--   **For gamma outputs, BOLD learns the static allocation with the fastest exponential decay of the probability of incorrect selection.**
--
--   Consider $M>2$ gamma systems. The observations $W_{x,k}$ are mutually independent, and $W_{x,k}$ is gamma distributed with shape $k_x>0$ and mean $\mu_x>0$. The means are distinct and $x^*$ is the best system. Let $X_1,X_2,\dots$ be the sampling decisions of the BOLD policy, started from positive prior estimates $\theta^0$, and let $N^n_x(\omega)$ be the number of samples of $x$ among the first $n$ decisions. For an allocation $\gamma$ with positive entries, write $U_x(\gamma)=\frac{\gamma_{x^*}k_{x^*}+\gamma_xk_x}{\gamma_{x^*}k_{x^*}/\mu_{x^*}+\gamma_xk_x/\mu_x}$, $\varphi(s)=s-1-\log s$, and
--   $$E(\gamma)=\min_{x\ne x^*}\Big[\gamma_{x^*}k_{x^*}\varphi\big(U_x(\gamma)/\mu_{x^*}\big)+\gamma_xk_x\varphi\big(U_x(\gamma)/\mu_x\big)\Big],$$
--   the objective $\Gamma(\gamma;\mu)$ of problem (2) for gamma outputs.
--
--   Then there is a probability vector $q$ with all $q_x>0$ such that:
--
--   1. $E(\beta)\le E(q)$ for every probability vector $\beta$ with positive entries;
--   2. every static sampling scheme with $N^n_x/n\to q_x$ has PICS decay rate $E(q)$:
--   $$-\frac1n\log P(\mathrm{IS}_n)\to E(q);$$
--   3. almost surely, BOLD's empirical sampling proportions converge to $q$:
--   $$\frac{N^n_x(\omega)}{n}\to q_x\quad\text{for all }x.$$
--
--   So the allocation that BOLD learns is the one with the largest large-deviations rate (1) for the probability of incorrect selection. This is the interpretation of the paper's main results (Section 3, pp. 3371–3374) in terms of the original objective (1)–(2) on p. 3369, here made fully rigorous for gamma (including exponential) outputs.
--
--   **Formalization Note.** The family is $\theta\mapsto\mathrm{Gamma}(k_x,k_x/\theta)$ for $\theta>0$, and a point mass for $\theta\le0$. BOLD is the predicate `IsBOLD`. $E$ is introduced by a `let` and written as an infimum over `{x // x ≠ xstar}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3369: eqs. (1)-(2) (PICS rate and its maximization); Section 3, pp. 3371-3374 (BOLD learns the optimal allocation), instantiated for gamma (including exponential) outputs (p. 3372)

import Theorems.hex_a4.hex_d4.Thm_BOLDSelect_Balance_gamma_pics_rate
import Theorems.hex_f2.hex_bc.Thm_BOLDSelect_Balance_bold_learns_gamma_optimal_allocation
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem bold_learns_gamma_pics_optimal_allocation
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμ : Function.Injective μ) (hμpos : ∀ x, 0 < μ x)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (k xstar * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar))) +
        γ x * (k x * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x))))
    ∃ q : Fin M → ℝ, (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → E β ≤ E q) ∧
      (∀ N : Fin M → ℕ → ℕ, (∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (q x))) →
        Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
          (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
            (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop (𝓝 (E q))) ∧
      ∀ᵐ ω ∂P, ∀ x : Fin M,
        Tendsto (fun n => (sampleCount (fun m => X m ω) n x : ℝ) / n) atTop (𝓝 (q x)) := by sorry

end BOLDSelect.Balance
