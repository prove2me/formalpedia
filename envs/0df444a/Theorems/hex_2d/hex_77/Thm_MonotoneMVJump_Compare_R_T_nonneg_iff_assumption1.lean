-- Prove2me | Theorems.hex_2d.hex_77.Thm_MonotoneMVJump_Compare_R_T_nonneg_iff_assumption1
-- name    : MonotoneMVJump.Compare.R_T_nonneg_iff_assumption1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T02:44:30.312565+00:00
-- url     : https://prove2.me/theorems/2d7726ea-9fb0-5e91-8722-235ec5720bd6
-- title:
--   Lemma 4 (core), p. 27 — $R_T\ge0$ a.s. if and only if Assumption 1 holds
-- statement:
--   Let $R$ be a solution of the linear SDE (38) started at $R_t=1$ from the initial data $(z,t)$, $t<T$:
--   $$dR_s=R_s\zeta(Z_s,s)(\mu(Z_s)-r)\,ds+R_s\zeta(Z_s,s)\sigma(Z_s)\,dW^1_s+R_{s-}\zeta(Z_s,s)\int_{\mathbb R}\gamma(Z_s,p)\,\tilde N(ds,dp).$$
--   Here $\zeta(z,s)=-\big(\mu(z)-r-\sigma(z)b(z)\rho_W G_z(z,s)/G(z,s)\big)/\Sigma(z)$. Then
--   $$R_T\ge0\ \text{ almost surely}\iff\text{Assumption 1 holds at }(z,t).$$
--   Assumption 1 says that, almost surely, every jump of $L$ in $(t,T]$ up to the time
--   $$\tau=\inf\{s>t:\zeta(Z_s,s)\gamma(Z_s,\Delta L_s)\mathbf 1_{\Delta L_s\neq0}=-1\}$$
--   satisfies $\zeta(Z_s,s)\gamma(Z_s,\Delta L_s)\ge-1$.
--
--   This is the core of Lemma 4. At a jump of $L$ with mark $p$ the process $R$ is multiplied by $1+\zeta\gamma(Z_s,p)$. Under Assumption 1 these factors are nonnegative until the first factor equal to $0$, after which $R$ stays at $0$. Conversely, a factor below $0$ before $\tau$ makes $R$ negative at that time, which is incompatible with $R_T\ge0$, because $R$ discounted by its drift is a martingale. Since the optimal MV wealth is $X_T=x-\frac1\theta G(z,t)+\frac1\theta G(z,t)R_T$ with $G<0$, the lemma says exactly when that wealth lies in the domain of monotonicity $\mathcal G_\theta$.
--
--   **Formalization Note** $R$ is any process satisfying `IsRProcess`, and Assumption 1 is the definition `Assumption1`, evaluated at the factor path $Z=Z^{z,t}$; $G=-e^F$ solves (20) in the paper's bounded class.
-- source:
--   B. Li, Z. Liang, L. Pang, Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model, arXiv:2211.14473v2, p. 27, proof of Lemma 4 ("If Assumption 1 holds, we have R_T ⩾ 0" and the converse part, "X_T ∈ G_θ is equivalent to R_T ⩾ 0 a.s."), with Assumption 1 on p. 17

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare

/-- Proof of Lemma 4 (p. 27): the solution `R` of (38) has `R_T ≥ 0` almost surely if and only
if Assumption 1 holds at `(z, t)`. -/
theorem R_T_nonneg_iff_assumption1 {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω)
    (hM : M.Standing) (hP1 : PropOneConditions M) (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G)
    (t : ℝ≥0) (ht : t < M.T) (z : ℝ) (Z : ℝ≥0 → Ω → ℝ) (hZ : M.IsFactor t z Z)
    (R : ℝ≥0 → Ω → ℝ) (hR : IsRProcess M G t Z R) :
    (∀ᵐ ω ∂M.P, 0 ≤ R M.T ω) ↔ Assumption1 M G t Z := by sorry

end MonotoneMVJump.Compare
