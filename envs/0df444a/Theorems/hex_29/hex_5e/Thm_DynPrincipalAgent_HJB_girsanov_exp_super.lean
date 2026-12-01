-- Prove2me | Theorems.hex_29.hex_5e.Thm_DynPrincipalAgent_HJB_girsanov_exp_super
-- name    : DynPrincipalAgent.HJB.girsanov_exp_super
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:02:59.339982+00:00
-- url     : https://prove2.me/theorems/295e3f4d-05a3-5416-b3b0-746cec41acd9
-- title:
--   Exponential supermartingale under a BMO Girsanov measure
-- statement:
--   Let $B$ be the Brownian motion of the setting, $0\le t\le T$, and $\mathbb F^t$ the Brownian filtration started at $t$. Let $\alpha$ and $Z$ satisfy the BMO conditions
--   $$\mathbb E\Big[\mathbf 1_A\int_s^T|\alpha_r|^2dr\Big]\le K_\alpha P(A),\qquad\mathbb E\Big[\mathbf 1_A\int_s^T|Z_r|^2dr\Big]\le K_Z P(A)$$
--   for all $s\in[t,T]$ and $A\in\mathcal F^t_s$, with $K_\alpha,K_Z\ge0$. Let $I$ and $J$ be the Itô integrals of $\alpha\mathbf 1_{[t,\infty)}$ and $Z\mathbf 1_{[t,\infty)}$. Let $Q$ be the Girsanov measure $dQ=\mathcal E_T\,dP$, where $\mathcal E_T=\exp\big(I_T-I_t-\frac12\int_t^T|\alpha_r|^2dr\big)$. Let $\lambda\ge0$, and let $g$ be a process with integrable paths on $[t,T]$ such that
--   $$\lambda g_r\le\tfrac12\alpha_r^2-\tfrac12(\alpha_r-\lambda Z_r)^2\qquad(t\le r\le T).$$
--   Then for all $t\le s\le u\le T$ and every $B\in\mathcal F^t_s$,
--   $$\mathbb E^Q\Big[\mathbf 1_B\exp\Big(-\lambda(J_u-J_s)+\lambda\int_s^ug_r\,dr\Big)\Big]\le Q(B).$$
--
--   In other words, $s\mapsto\exp\big(-\lambda(J_s-\int_t^sg_rdr)\big)$ is a $Q$-supermartingale. In the proof of Proposition 6.1 it is applied with $g$ the drift $f+H$ of the forward utility $\mathcal X$ and $\lambda=\Lambda_0^{-3}$, where $\lambda(f+H)-\tfrac12\alpha^2\le-\tfrac12(\alpha-\lambda Z)^2$ by Assumption 2.2. It shows that $e^{-\lambda(\mathcal X_s-\mathcal X_{\tau})}$ is a $Q$-supermartingale, which controls how fast the agent's utility can fall to the quitting barrier after a hiring time.
--
--   **Formalization Note** $Q$-expectations are lower Lebesgue integrals against the density $\mathcal E_T$; the drift integral $\int_s^u g$ is a Bochner integral over $[s,u]$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 6.1 (i), Appendix p. 45 (the step bounding P^{ζ,Z}(τ_i<T) via the dynamics of 𝒳 after τ_i under P^{ζ,Z}); BMO exponentials as in N. Kazamaki, Continuous Exponential Martingales and BMO, LNM 1579, Section 2.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem girsanov_exp_super {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (t T : ℝ≥0) (ht : t ≤ T)
    (α Z g I J : ℝ≥0 → Ω → ℝ) (Ka Kz l : ℝ) (hKa : 0 ≤ Ka) (hKz : 0 ≤ Kz)
    (hα : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖α r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Ka * S.P A)
    (hZ : ∀ s : ℝ≥0, t ≤ s → s ≤ T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal Kz * S.P A)
    (hI : IsItoIntegral (S.filt t) S.P T S.B (startAt t α) I)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (startAt t Z) J)
    (hg : ∀ r : ℝ≥0, t ≤ r → r ≤ T → ∀ ω,
      l * g r ω ≤ (1 / 2) * (α r ω) ^ 2 - (1 / 2) * (α r ω - l * Z r ω) ^ 2)
    (hgi : ∀ᵐ ω ∂S.P, IntegrableOn (fun r : ℝ => g r.toNNReal ω) (Icc (t : ℝ) T))
    (s u : ℝ≥0) (hts : t ≤ s) (hsu : s ≤ u) (huT : u ≤ T)
    (B : Set Ω) (hB : MeasurableSet[S.filt t s] B) :
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) *
      ENNReal.ofReal (Real.exp (-l * (J u ω - J s ω) + l * ∫ r in Icc (s : ℝ) u, g r.toNNReal ω))
        ∂S.P ≤
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp
        (I T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) T, (α r.toNNReal ω) ^ 2)) ∂S.P := by sorry
end DynPrincipalAgent.HJB
