-- Prove2me | Theorems.hex_30.hex_14.Thm_DynPrincipalAgent_HJB_exp_bmo_ainf
-- name    : DynPrincipalAgent.HJB.exp_bmo_ainf
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:31:43.890122+00:00
-- url     : https://prove2.me/theorems/3014411b-9c91-5fd0-a1ad-1e935e903ff8
-- title:
--   $A_\infty$ estimate for a BMO stochastic exponential
-- statement:
--   Let $B$, $0\le t\le T$, $\mathbb F^t$, $\beta$, $I=\int\beta\mathbf 1_{[t,\infty)}dB$ and the BMO constant $K\ge0$ be as in `exp_bmo_cond_unit_mean`. Write
--   $$\mathcal E_u=\exp\Big(I_u-I_t-\frac12\int_t^u|\beta_r|^2dr\Big),\qquad u\in[t,T],$$
--   for the stochastic exponential. Fix $s\in[t,T]$, a set $A\in\mathcal F^t_s$, and a measurable event $B$ whose conditional probability given $\mathcal F^t_s$ is at most $1/2$, in the sense that $P(A'\cap B)\le\frac12P(A')$ for every $A'\in\mathcal F^t_s$. Put $\eta=e^{-K-1}$. Then
--   $$\Big(1-\frac{\eta}{e}\Big)\,\mathbb E\big[\mathbf 1_{A\cap B}\,\mathcal E_T\big]\;\le\;(1-\eta)\,\mathbb E\big[\mathbf 1_A\,\mathcal E_s\big].$$
--
--   Since $\mathbb E[\mathbf 1_A\mathcal E_T]=\mathbb E[\mathbf 1_A\mathcal E_s]$, this is an $A_\infty$-type estimate. Under the Girsanov measure $dQ=\mathcal E_T\,dP$, an event of conditional $P$-probability at most $1/2$ has conditional $Q$-probability at most $\theta=(1-\eta)/(1-\eta/e)<1$, a constant depending only on the BMO norm. It is the key step in Kazamaki's proof that BMO is invariant under a Girsanov change of measure with a BMO drift, which the paper uses around (2.3)–(2.4) and in Lemma 2.5.
--
--   **Formalization Note** Expectations are lower Lebesgue integrals of the nonnegative exponentials, and the constants appear as `ENNReal.ofReal` of $1-e^{-K-2}$ and $1-e^{-K-1}$.
-- source:
--   N. Kazamaki, Continuous Exponential Martingales and BMO, LNM 1579, Springer 1994, Section 3.1 (reverse Hölder / A_∞ property of BMO exponentials) and Theorem 3.3; used for (2.3)–(2.4) and Lemma 2.5 of J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem exp_bmo_ainf {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (β I : ℝ≥0 → Ω → ℝ) (K : ℝ) (hK0 : 0 ≤ K)
    (hβ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖β r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal K * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t β) I)
    (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ T) (A : Set Ω) (hA : MeasurableSet[S.filt t s] A)
    (B : Set Ω) (hBm : MeasurableSet B)
    (hB : ∀ A' : Set Ω, MeasurableSet[S.filt t s] A' → S.P (A' ∩ B) ≤ 2⁻¹ * S.P A') :
    ENNReal.ofReal (1 - Real.exp (-K - 2)) * ∫⁻ ω in A ∩ B, ENNReal.ofReal (Real.exp
      (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (β r.toNNReal ω) ^ 2)) ∂S.P ≤
    ENNReal.ofReal (1 - Real.exp (-K - 1)) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp
      (I s ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) s, (β r.toNNReal ω) ^ 2)) ∂S.P := by sorry
end DynPrincipalAgent.HJB
