-- Prove2me | Theorems.hex_19.hex_82.Thm_BOLDSelect_Balance_bold_choice_bernoulli
-- name    : BOLDSelect.Balance.bold_choice_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:28:52.617567+00:00
-- url     : https://prove2.me/theorems/1982712e-0a47-5f2a-abb0-f20bff74f4bd
-- title:
--   Bernoulli: the BOLD rule (12)-(13) in closed form (Bernoulli analogue of (14)-(15))
-- statement:
--   **The BOLD sampling rule (12)–(13) in closed form for Bernoulli outputs.**
--
--   Suppose system $x$ produces Bernoulli outputs, so that the member with mean $\theta\in(0,1)$ is $\mathrm{Bernoulli}(\theta)$. Consider a state of the algorithm with sample sizes $N_x\ge1$ and sample means $\theta_x\in(0,1)$, where the current best $b$ is unique ($\arg\max_x\theta_x=\{b\}$). Write $\operatorname{logit}t=\log t-\log(1-t)$ and $K(u\|\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta}$ for the Bernoulli rate function. For every $x$ let $U_x\in(0,1)$ be defined by
--   $$\operatorname{logit}U_x=\frac{N_b\operatorname{logit}\theta_b+N_x\operatorname{logit}\theta_x}{N_b+N_x},\qquad\text{i.e. } U_x=\frac1{1+e^{-(\cdots)}}.$$
--   This is the solution $u^n_{b,x}$ of (10). Then a choice $c$ is allowed by BOLD (Figure 1, p. 3372) if and only if:
--
--   1. if $\displaystyle\sum_{x\ne b}\frac{K(U_x\|\theta_b)}{K(U_x\|\theta_x)}>1$, which is condition (12), then $c=b$;
--   2. otherwise $c\ne b$, and $c$ minimizes over $x\ne b$ the quantity (13)
--   $$\Gamma_{b,x}=N_b\,K(U_x\|\theta_b)+N_x\,K(U_x\|\theta_x).$$
--
--   This is the Bernoulli analogue of the explicit normal form (14)–(15) of the BOLD rule on p. 3372, following the paper's remark that for other families "one should derive $I_x$ in that setting and obtain an explicit form for (12)–(13)".
--
--   **Formalization Note.** BOLD's allowed choices are the predicate `BOLDChoice Fam N θ c`. The Bernoulli family is $(1-\bar\theta)\delta_0+\bar\theta\delta_1$, where $\bar\theta$ is $\theta$ clamped to $[0,1]$. $U$ is introduced by a `let`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Figure 1 and p. 3372: the BOLD rule (12)-(13) and its explicit normal form (14)-(15); explicit forms for other families (Chen and Ryzhov 2019a), here Bernoulli outputs

import Theorems.hex_bb.hex_ff.Thm_BOLDSelect_Balance_balanceSum_bernoulli
import Theorems.hex_6a.hex_67.Thm_BOLDSelect_Balance_gammaRate_bernoulli

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_choice_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hN : ∀ x, 0 < N x) (hθ : ∀ x, 0 < θ x ∧ θ x < 1)
    (b : Fin M) (hb : argmaxSet θ = {b}) (c : Fin M) :
    let U : Fin M → ℝ := fun x => 1 / (1 + Real.exp (-(((N b : ℝ) *
      (Real.log (θ b) - Real.log (1 - θ b)) + (N x : ℝ) * (Real.log (θ x) - Real.log (1 - θ x))) /
      ((N b : ℝ) + (N x : ℝ)))))
    BOLDChoice Fam N θ c ↔
      ((1 < ∑ x ∈ univ.erase b,
          (U x * Real.log (U x / θ b) + (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) /
          (U x * Real.log (U x / θ x) + (1 - U x) * Real.log ((1 - U x) / (1 - θ x)))) → c = b) ∧
      (¬ (1 < ∑ x ∈ univ.erase b,
          (U x * Real.log (U x / θ b) + (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) /
          (U x * Real.log (U x / θ x) + (1 - U x) * Real.log ((1 - U x) / (1 - θ x)))) →
        c ≠ b ∧ ∀ x, x ≠ b →
          (N b : ℝ) * (U c * Real.log (U c / θ b) + (1 - U c) * Real.log ((1 - U c) / (1 - θ b))) +
              (N c : ℝ) * (U c * Real.log (U c / θ c) +
                (1 - U c) * Real.log ((1 - U c) / (1 - θ c))) ≤
            (N b : ℝ) * (U x * Real.log (U x / θ b) +
                (1 - U x) * Real.log ((1 - U x) / (1 - θ b))) +
              (N x : ℝ) * (U x * Real.log (U x / θ x) +
                (1 - U x) * Real.log ((1 - U x) / (1 - θ x)))) := by sorry

end BOLDSelect.Balance
