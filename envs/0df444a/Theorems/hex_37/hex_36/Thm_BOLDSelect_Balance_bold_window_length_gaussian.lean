-- Prove2me | Theorems.hex_37.hex_36.Thm_BOLDSelect_Balance_bold_window_length_gaussian
-- name    : BOLDSelect.Balance.bold_window_length_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:09:27.476163+00:00
-- url     : https://prove2.me/theorems/37362575-7d2e-5925-9752-8c21ea044027
-- title:
--   Normal BOLD: gap between samples of $z$ is $\le G_0+G_1\eta t_0$ (deterministic window lemma)
-- statement:
--   This is the deterministic window lemma behind the Theorem 4 outline (p. 3375). For a normal BOLD path, it bounds the time between two consecutive samples of a suboptimal $z$ by a constant plus a multiple of $\eta t_0$. Here $\eta$ controls how much the empirical gap ratios move inside the window. Under the law of the iterated logarithm, $\eta=O(\sqrt{\log\log t_0/t_0})$, which yields the paper's $O(\sqrt{n\log\log n})$ bound.
--
--   Let $F_x=\mathcal N(\theta,\lambda_x^2)$, and let $x^0,x^1,\dots$ be a BOLD run with sample sizes $N^t_x$ and sample means $\theta^t_x$. Fix $b$ (the leader) and $z\neq b$, and let $Y$ be the set of alternatives other than $b$ and $z$. Fix constants $\ell^*,\ell_z>0$, $u_z,\beta,R\ge0$, $\kappa>0$ and $u_y\ge0$. Write
--   $$
--   \rho^t_y=\frac{(\theta^t_y-\theta^t_b)^2}{(\theta^t_z-\theta^t_b)^2},\qquad
--   E_t=\sum_{x\neq b}\frac{(N^t_x)^2}{\lambda_x^2}-\frac{(N^t_b)^2}{\lambda_b^2}.
--   $$
--   Then there are constants $G_0,G_1$ with the following property. Let $1\le t_0<t_1$, $\eta\ge0$ and numbers $\rho^+_y$ be such that:
--
--   1. for every $t\in[t_0,t_1]$, $b$ is the unique maximiser of $\theta^t$ and all $N^t_x>0$;
--   2. $z$ is sampled at $t_0$ and not at any time strictly between $t_0$ and $t_1$;
--   3. $N^{t_0}_b\ge\ell^*t_0$, $\ell_zt_0\le N^{t_0}_z\le u_zt_0$, and $N^{t_1}_y\le u_yt_0$ for $y\in Y$;
--   4. for $y\in Y$: $0\le\rho^+_y\le R$, $\rho^{t_0}_y\le 1+\rho^+_y$, $\rho^{t_0}_y\le R$, and $|\rho^{t_0}_y-\rho^t_y|\le\eta$ for $t_0<t<t_1$;
--   5. $|E_{t_0}|\le\beta t_0$ and $|E_{t_1}|\le\beta t_0$;
--   6. (strict margin) $\dfrac{\lambda_b^4}{(\ell^*)^3}\displaystyle\sum_{y\in Y}\frac{u_y^3\rho^+_y}{\lambda_y^4}\le1-\kappa$.
--
--   Then
--   $$
--   t_1-t_0\le G_0+G_1\,\eta\,t_0 .
--   $$
--
--   Hypothesis 6 is where the optimality conditions enter. At the optimal allocation, with $u_y/\ell^*$ close to $\alpha_y/\alpha_{x^*}$ and $\rho^+_y$ close to $(\delta_y^2/\delta_z^2-1)^+$, it is the strict inequality of `normal_starvation_margin`. Hypothesis 5 is the total-balance band of `bold_normal_total_balance_proportions`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, proof outline of Theorem 4, p. 3375 (samples of x* and of y != z between two samples of z are O(sqrt(n loglog n))); BOLD rules (12)-(13), Figure 1, p. 3372; conditions (7)-(8), p. 3371.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem bold_window_length_gaussian {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hX : IsBOLD Fam θ0 w xs)
    (b z : Fin M) (hzb : z ≠ b) (lst lz uz β κ R : ℝ) (u : Fin M → ℝ)
    (hlst : 0 < lst) (hlz : 0 < lz) (huz : 0 ≤ uz) (hβ : 0 ≤ β) (hκ : 0 < κ) (hR : 0 ≤ R)
    (hu : ∀ y, 0 ≤ u y) :
    ∃ G0 G1 : ℝ, ∀ (t0 t1 : ℕ) (η : ℝ) (ρp : Fin M → ℝ), 1 ≤ t0 → t0 < t1 → 0 ≤ η →
      (∀ t, t0 ≤ t → t ≤ t1 →
        argmaxSet (sampleMean θ0 w xs t) = {b} ∧ ∀ x, 0 < sampleCount xs t x) →
      xs t0 = z → (∀ t, t0 < t → t < t1 → xs t ≠ z) →
      lst * t0 ≤ sampleCount xs t0 b → lz * t0 ≤ sampleCount xs t0 z →
      (sampleCount xs t0 z : ℝ) ≤ uz * t0 →
      (∀ y ∈ (Finset.univ.erase b).erase z,
        (sampleCount xs t1 y : ℝ) ≤ u y * t0 ∧ 0 ≤ ρp y ∧ ρp y ≤ R ∧
        (sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
          (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 ≤ 1 + ρp y ∧
        (sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
          (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 ≤ R ∧
        ∀ t, t0 < t → t < t1 →
          |(sampleMean θ0 w xs t0 y - sampleMean θ0 w xs t0 b) ^ 2 /
              (sampleMean θ0 w xs t0 z - sampleMean θ0 w xs t0 b) ^ 2 -
            (sampleMean θ0 w xs t y - sampleMean θ0 w xs t b) ^ 2 /
              (sampleMean θ0 w xs t z - sampleMean θ0 w xs t b) ^ 2| ≤ η) →
      |∑ x ∈ Finset.univ.erase b, (sampleCount xs t0 x : ℝ) ^ 2 / s x -
          (sampleCount xs t0 b : ℝ) ^ 2 / s b| ≤ β * t0 →
      |∑ x ∈ Finset.univ.erase b, (sampleCount xs t1 x : ℝ) ^ 2 / s x -
          (sampleCount xs t1 b : ℝ) ^ 2 / s b| ≤ β * t0 →
      (s b : ℝ) ^ 2 / lst ^ 3 *
          ∑ y ∈ (Finset.univ.erase b).erase z, u y ^ 3 * ρp y / (s y : ℝ) ^ 2 ≤ 1 - κ →
      (t1 : ℝ) - t0 ≤ G0 + G1 * η * t0 := by sorry

end BOLDSelect.Balance
