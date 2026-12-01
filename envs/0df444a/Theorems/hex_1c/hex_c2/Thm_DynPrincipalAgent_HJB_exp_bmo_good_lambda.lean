-- Prove2me | Theorems.hex_1c.hex_c2.Thm_DynPrincipalAgent_HJB_exp_bmo_good_lambda
-- name    : DynPrincipalAgent.HJB.exp_bmo_good_lambda
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:45:50.895681+00:00
-- url     : https://prove2.me/theorems/1cc25c00-780d-5b89-b511-53615cf590d3
-- title:
--   Good-$\lambda$ inequality for BMO energy under a Girsanov measure
-- statement:
--   Let $B$ be the Brownian motion of the setting, $0\le t\le T$, and $\mathbb F^t=(\mathcal F^t_u)_u$ the Brownian filtration started at $t$. Let $\beta$ and $Z$ be two processes satisfying the BMO conditions with constants $K_\beta\ge0$ and $K_Z\ge0$:
--   $$\mathbb E\Big[\mathbf 1_A\int_s^T|\beta_r|^2dr\Big]\le K_\beta P(A),\qquad \mathbb E\Big[\mathbf 1_A\int_s^T|Z_r|^2dr\Big]\le K_Z P(A)$$
--   for all $s\in[t,T]$ and $A\in\mathcal F^t_s$. Assume that $Z\mathbf 1_{[t,\infty)}$ is progressive and that $I$ is the Itô integral of $\beta\mathbf 1_{[t,\infty)}$. Let
--   $$\mathcal E_T=\exp\Big(I_T-I_t-\frac12\int_t^T|\beta_r|^2dr\Big),\qquad Q(F)=\mathbb E[\mathbf 1_F\,\mathcal E_T],\qquad \langle Z\rangle=\int_t^T|Z_r|^2dr.$$
--   Put $c=2K_Z+1$. Then for every level $a\in[0,\infty]$,
--   $$\big(1-e^{-K_\beta-2}\big)\,Q\big(\langle Z\rangle>a+c\big)\;\le\;\big(1-e^{-K_\beta-1}\big)\,Q\big(\langle Z\rangle>a\big).$$
--
--   This is a good-$\lambda$ inequality: raising the level by the fixed amount $c$ multiplies the $Q$-tail of the energy by at most $\theta=(1-e^{-K_\beta-1})/(1-e^{-K_\beta-2})<1$. Iterating it gives geometric decay of the $Q$-tails of $\langle Z\rangle$, and hence $Q$-integrability of $\langle Z\rangle$. This is Kazamaki's invariance of BMO under a Girsanov change of measure with a BMO drift, which the paper uses around (2.3)–(2.4) and in Lemma 2.5.
--
--   **Formalization Note** $Q$-probabilities are written as lower Lebesgue integrals of $\mathcal E_T$ over the level sets, and the energy $\langle Z\rangle$ is an extended nonnegative real.
-- source:
--   N. Kazamaki, Continuous Exponential Martingales and BMO, LNM 1579, Springer 1994, Theorem 3.6 (Girsanov invariance of BMO) via the A_∞/good-λ argument of Section 3.1; used for (2.3)–(2.4) and Lemma 2.5 of J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem exp_bmo_good_lambda {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (β I Z : ℝ≥0 → Ω → ℝ) (Kb Kz : ℝ) (hKb : 0 ≤ Kb) (hKz : 0 ≤ Kz)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kb * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hZp : IsStronglyProgressive (S.filt t) (startAt t Z)) (a : ℝ≥0∞) :
    ENNReal.ofReal (1 - Real.exp (-Kb - 2)) * ∫⁻ ω in {ω | a + ENNReal.ofReal (2 * Kz + 1) <
        ∫⁻ r in Icc (t : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2}, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P ≤
    ENNReal.ofReal (1 - Real.exp (-Kb - 1)) * ∫⁻ ω in {ω | a <
        ∫⁻ r in Icc (t : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2}, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P := by sorry
end DynPrincipalAgent.HJB
