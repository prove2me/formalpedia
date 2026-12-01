-- Prove2me | Theorems.hex_24.hex_31.Thm_BenchmarkTracking_Verification_theorem_4_1_ii_optimality
-- name    : BenchmarkTracking.Verification.theorem_4_1_ii_optimality
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T05:26:12.4496+00:00
-- url     : https://prove2.me/theorems/2431c066-2474-5c6a-b961-3d3908721d01
-- title:
--   Theorem 4.1(ii): the feedback strategy (4.3)–(4.4) is admissible and optimal
-- statement:
--   This is the optimality statement of Theorem 4.1(ii).
--
--   Let the model parameters satisfy the standing assumptions, $\mu_Z>\kappa_2$ and $\sigma_B\neq0$. There is $\rho_0>0$ such that for every discount rate $\rho>\rho_0$ the following holds. Let $u$ be the function (4.1) built from the probabilistic representation (3.1) on any probability space carrying a standard three-dimensional Brownian motion, and let
--   $$
--   \theta^*(x,h,z)=-(\sigma\sigma^\top)^{-1}\frac{\mu u_x-\sigma_B\sigma\gamma u_{xh}+\sigma_Z\sigma\eta z(u_{xx}-u_{xz})}{u_{xx}},\qquad c^*(x,h,z)=u_x^{\frac1{p-1}}
--   $$
--   be the feedback control (4.3). Then for every $(x,h,z)\in\mathbb R^3_+$ there exist a filtered probability space satisfying the usual conditions with a $d$-dimensional $\mathbb F$-Brownian motion $W$, and a solution $X^*$ of the controlled reflected system (4.4) started at $(x,h,z)$, such that:
--
--   1. the feedback strategy $\theta^*_t=\theta^*(X^*_t,I_t,Z_t)$, $c^*_t=c^*(X^*_t,I_t,Z_t)$ is admissible, $(\theta^*,c^*)\in\mathbb U^r$;
--   2. the expected discounted capital injection is finite, $\mathbb E\big[\int_0^\infty e^{-\rho t}dL^{X^*}_t\big]<\infty$;
--   3. the strategy attains the value:
--   $$
--   \mathbb E\Big[\int_0^\infty e^{-\rho t}\frac{(c^*_t)^p}p\,dt\Big]=u(x,h,z)+\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho t}dL^{X^*}_t\Big],
--   $$
--   that is, $J(x,h,z;\theta^*,c^*)=u(x,h,z)$.
--
--   With the verification inequality $J\le u$ for all admissible strategies, this shows that $(\theta^*,c^*)$ is an optimal strategy in feedback form.
--
--   **Formalization Note** Solutions of (4.4) are weak solutions: the probability space and the Brownian motion are part of the conclusion. The utility term is computed in the extended reals, as in the verification inequality.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, pp. 19-27, Theorem 4.1(ii), eqs. (4.3)-(4.4) and the equality case; proof pp. 19-27, (4.7), (4.45)

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE
import Definitions.hex_41.hex_d3.Def_BenchmarkTracking_Verification_Control

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem theorem_4_1_ii_optimality {d : ℕ} (M : Params d) (hM : M.Standing) (hZ : M.kappa2 < M.muZ)
    (hσB : M.sigmaB ≠ 0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ < ρ →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (B : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin 3)), EthierKurtz.IsStandardBrownian P₀ B →
      (∀ x h z : ℝ, 0 ≤ x → 0 ≤ h → 0 ≤ z →
        ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (Pr : Measure Ω) (F : Filtration ℝ≥0 mΩ)
          (W : Ω → ℝ → Fin d → ℝ) (X : ℝ≥0 → Ω → ℝ) (J : Fin d → ℝ≥0 → Ω → ℝ),
          IsControlBasis Pr F W ∧
          IsFeedbackSolution M Pr F W (uPrimal M ρ P₀ B) x h z X J ∧
          costTerm M ρ Pr W (thetaProc M W (uPrimal M ρ P₀ B) h z X)
              (cProc M W (uPrimal M ρ P₀ B) h z X) J x h z < ∞ ∧
          utilityTerm M ρ Pr (cProc M W (uPrimal M ρ P₀ B) h z X) =
            (uPrimal M ρ P₀ B x h z : EReal) +
              (M.beta : EReal) *
                (costTerm M ρ Pr W (thetaProc M W (uPrimal M ρ P₀ B) h z X)
                  (cProc M W (uPrimal M ρ P₀ B) h z X) J x h z : EReal)) := by sorry

end BenchmarkTracking.Verification
