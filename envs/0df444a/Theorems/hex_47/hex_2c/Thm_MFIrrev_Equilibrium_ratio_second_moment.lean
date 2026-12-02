-- Prove2me | Theorems.hex_47.hex_2c.Thm_MFIrrev_Equilibrium_ratio_second_moment
-- name    : MFIrrev.Equilibrium.ratio_second_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:16:00.297161+00:00
-- url     : https://prove2.me/theorems/472c6860-c179-5a98-be46-efdcf73ccadf
-- title:
--   $E[V(Y_{s+h}/Y_s-1)^2]=h\,E[V\sigma^2_{\varepsilon_s}]+O(h^{3/2})E[V]$
-- statement:
--   Work in the setting of Section 2 with $p_1,p_2>0$. Let $Y$ be the uncontrolled capacity started at $1$,
--
--   $$Y_t=\exp\Big(-\delta t-\tfrac12\int_0^t\sigma^2_{\varepsilon_u}\,du+\int_0^t\sigma_{\varepsilon_u}\,dB_u\Big),\qquad t\ge0,$$
--
--   and, for $s\ge0$ and $h>0$, let $R_{s,h}=Y_{s+h}/Y_s$ be its growth factor over $[s,s+h]$. There is a constant $C$, depending only on the model parameters, such that for all $s\ge0$, all $h\in(0,1]$ and every nonnegative, integrable, $\mathcal F_s$-measurable random variable $V$,
--
--   $$\Big|\,E\big[V\,(R_{s,h}-1)^2\big]-h\,E\big[V\,\sigma^2_{\varepsilon_s}\big]\Big|\le C\,h^{3/2}\,E[V].$$
--
--   In words: conditionally on $\mathcal F_s$, the mean square relative increment of the capacity over a short interval is $\sigma^2_{\varepsilon_s}h$ up to an error $O(h^{3/2})$. This is the discrete form of the quadratic-variation identity $d\langle X\rangle_t=\sigma^2_{\varepsilon_t}X_t^2\,dt$ which produces the second-order term $\tfrac12\sigma_i^2y^2w''$ of the generator $\mathcal L$ (4.6) when Itô's formula is applied to $e^{-\rho t}w(X_t,\varepsilon_t)$ in the verification argument of Proposition 4.1.
--
--   **Formalization Note** $Y$ is `Y m S 1`, and the hypothesis on $V$ is `Measurable[S.ℱ s] V`. Positivity of the switching intensities is used to bound the time the chain spends away from $\varepsilon_s$ during $[s,s+h]$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Section 2, eq. (2.4) (capacity dynamics) and Appendix A, proof of Proposition 4.1, verification theorem, application of Itô–Meyer's formula to e^{-ρt}w(X_t, ε_t) leading to (A.9) with the generator (4.6), pp. 26–27

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem ratio_second_moment (m : Params) (hp : ∀ j, 0 < m.p j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s h : ℝ≥0), 0 < (h : ℝ) → (h : ℝ) ≤ 1 →
      ∀ V : Ω → ℝ, Measurable[S.ℱ s] V → (∀ ω, 0 ≤ V ω) → Integrable V P →
      |∫ ω, V ω * (Y m S 1 (s + h) ω / Y m S 1 s ω - 1) ^ 2 ∂P
          - h * ∫ ω, V ω * m.σ (S.ε s ω) ^ 2 ∂P| ≤ C * Real.sqrt h ^ 3 * ∫ ω, V ω ∂P := by sorry
end MFIrrev.Equilibrium
