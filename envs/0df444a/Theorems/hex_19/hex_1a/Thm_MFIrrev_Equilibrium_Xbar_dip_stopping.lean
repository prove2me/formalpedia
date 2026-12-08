-- Prove2me | Theorems.hex_19.hex_1a.Thm_MFIrrev_Equilibrium_Xbar_dip_stopping
-- name    : MFIrrev.Equilibrium.Xbar_dip_stopping
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:06:33.801787+00:00
-- url     : https://prove2.me/theorems/191ab77d-f47d-5835-aac4-46d8625ea9ef
-- title:
--   Immediate dip of $\bar X$ after a stopping time
-- statement:
--   Work in the regime-switching setting of Section 2 under the standing assumptions $\delta>0$, $\sigma_1,\sigma_2>0$ and $0<p_1,p_2<1$. For an initial capacity $x>0$ let $\bar X^x$ be the process (4.14), $\bar X^x_t=x\exp\big(-\delta t+\tfrac12\int_0^t\sigma^2_{\varepsilon_u}du+\int_0^t\sigma_{\varepsilon_u}dB_u\big)$.
--
--   Let $T$ be any $\mathbb F$-stopping time with values in $[0,\infty]$. Then, almost surely on $\{T<\infty\}$, the process dips strictly below its value at $T$ immediately after $T$:
--
--   $$\forall h>0\ \ \exists s\in[0,h):\qquad \bar X^x_{T+s}<\bar X^x_T.$$
--
--   This is the version at stopping times of the immediate-dip property at time $0$. It shows that the boundary points of the stopping region $\{y\le a_j\}$ are regular for the hitting time $\tau^\star=\inf\{t:\bar X_t\le a_{\varepsilon_t}\}$ of Proposition 4.2(iii): once the process reaches the boundary, it enters the interior of the stopping region at once. This is used to show that discrete approximations of $\tau^\star$ converge to $\tau^\star$.
--
--   **Formalization Note** On $\{T<\infty\}$ the value of $T$ is read through `WithTop.untopD 0`; times are in $\mathbb R_{\ge0}$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.14) and Proposition 4.2(iii) (optimality of the hitting time; regularity of the boundary via the strong Markov property)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_dip_stopping (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (x : ℝ) (hx : 0 < x) (T : Ω → WithTop ℝ≥0) (hT : IsStoppingTime S.ℱ T) :
    ∀ᵐ ω ∂P, T ω ≠ ⊤ → ∀ h : ℝ≥0, 0 < h → ∃ s : ℝ≥0, s < h ∧
      Xbar m S x ((T ω).untopD 0 + s) ω < Xbar m S x ((T ω).untopD 0) ω := by sorry
end MFIrrev.Equilibrium
