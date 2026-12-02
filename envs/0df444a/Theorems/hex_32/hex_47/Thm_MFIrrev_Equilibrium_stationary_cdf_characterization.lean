-- Prove2me | Theorems.hex_32.hex_47.Thm_MFIrrev_Equilibrium_stationary_cdf_characterization
-- name    : MFIrrev.Equilibrium.stationary_cdf_characterization
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T06:40:25.340647+00:00
-- url     : https://prove2.me/theorems/324738cf-b27b-582f-8d69-a7b8e24056bb
-- title:
--   Limit law of the barrier-controlled capacity: its log-CDF is the nondecreasing solution of (4.26)
-- statement:
--   Assume $\delta>0$, $\sigma_1,\sigma_2>0$ and $0<p_1,p_2<1$. Fix barriers $a=(a_1,a_2)\in(0,\infty)^2$, put $b_i=\ln a_i$, and fix an initial state $(x,i)$ with $x>0$. Let $X^{a}$ be the capacity controlled by the barrier (reflection) control (4.11) at $a$, so that $Z_t=\ln X^a_t$ is reflected upward at $b_{\varepsilon_t}$.
--
--   Then $(X^a_t,\varepsilon_t)$ has a limit law $p_\infty$: $\mathbb E_{(x,i)}[f(X^a_t,\varepsilon_t)]\to\int f\,dp_\infty$ for every bounded continuous $f$. It puts no mass on $(-\infty,0]\times\{j\}$, and its log-CDF is characterized by (4.26). Precisely, let $\Pi:\mathbb R\times\{1,2\}\to\mathbb R$ satisfy
--
--   1. each $\Pi(\cdot,j)$ is nondecreasing and $\Pi(z,j)=0$ for $z<b_j$;
--   2. each $\Pi(\cdot,j)$ is continuous on $\mathbb R$, of class $C^1$ on $\mathbb R\setminus\{b_j\}$ and of class $C^2$ on $\mathbb R\setminus\{b_1,b_2\}$;
--   3. for $z>b_j$, $z\notin\{b_1,b_2\}$,
--   $$\tfrac12\sigma_j^2\,\Pi''(z,j)+\big(\delta+\tfrac12\sigma_j^2\big)\Pi'(z,j)+\sum_{k=1}^2P_{kj}\,\Pi(z,k)=0;$$
--   4. $\Pi(z,j)\to\pi_j$ as $z\to\infty$.
--
--   Then for all $y>0$ and $j\in\{1,2\}$,
--   $$p_\infty\big((-\infty,y]\times\{j\}\big)=\Pi(\ln y,j).$$
--
--   This is the probabilistic input of Section 4.2. By Budhiraja and Liu (2012, Theorem 2), the reflected pair $(Z_t,\varepsilon_t)$ is positive recurrent with a unique stationary distribution. By the adaptation of D'Auria and Kella (2012, Theorem 1) quoted in the paper, its CDF is the unique solution with nondecreasing components of (4.26). Together with the explicit solution (4.32) it yields Proposition 4.6.
--
--   **Formalization Note** The coupling term is written $\sum_kP_{kj}\Pi(z,k)$ (forward equation); the display (4.26) prints the indices of $P$ the other way round, see the mission discussion. The statement is symmetric in the regimes and covers every order of the barriers; the source writes the case $a_1<a_2$. Regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Section 4.2, p. 20: existence of the stationary distribution (Budhiraja–Liu 2012, Thm. 2) and its characterization (4.26) (D'Auria–Kella 2012, Thm. 1)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem stationary_cdf_characterization (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j) (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ ∧
      (∀ j : Fin 2, μ (Iic 0 ×ˢ {j}) = 0) ∧
      ∀ F : ℝ → Fin 2 → ℝ,
        (∀ j, Monotone fun z => F z j) →
        (∀ j, ∀ z, z < Real.log (a j) → F z j = 0) →
        (∀ j, Continuous fun z => F z j) →
        (∀ j, ContDiffOn ℝ 1 (fun z => F z j) {Real.log (a j)}ᶜ) →
        (∀ j, ContDiffOn ℝ 2 (fun z => F z j) {Real.log (a 0), Real.log (a 1)}ᶜ) →
        (∀ j, ∀ z, Real.log (a j) < z → z ≠ Real.log (a 0) → z ≠ Real.log (a 1) →
          m.σ j ^ 2 / 2 * deriv (deriv fun y => F y j) z
            + (m.δ + m.σ j ^ 2 / 2) * deriv (fun y => F y j) z
            + ∑ k, genMat m k j * F z k = 0) →
        (∀ j, Tendsto (fun z => F z j) atTop (𝓝 (piStat m j))) →
        ∀ y : ℝ, 0 < y → ∀ j : Fin 2, μ (Iic y ×ˢ {j}) = ENNReal.ofReal (F (Real.log y) j) := by sorry
end MFIrrev.Equilibrium
