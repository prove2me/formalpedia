-- Prove2me | Theorems.hex_08.hex_99.Thm_MonotoneMVJump_Compare_rep_37
-- name    : MonotoneMVJump.Compare.rep_37
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T02:41:21.988089+00:00
-- url     : https://prove2.me/theorems/0899a631-2b71-501f-992b-f1976db2c5e7
-- title:
--   p. 23 — the wealth under the feedback (37) is $X_s=D+(x-D)R_s$
-- statement:
--   Fix a target $D\in\mathbb R$ and the initial data $(x,z,t)$, $t<T$. Let $(\pi,X)$ be an admissible pair of the auxiliary Problem 3, $\pi\in\mathcal B_{x,z,t}$ with wealth $X$, whose strategy is the feedback (37):
--   $$\pi_s=-\frac{X_{s-}-D}{\Sigma(Z_s)}\Big[\mu(Z_s)-r-\sigma(Z_s)b(Z_s)\rho_W\frac{G_z(Z_s,s)}{G(Z_s,s)}\Big]=(X_{s-}-D)\,\zeta(Z_s,s),\qquad t\le s\le T .$$
--   Let $R$ be a solution of the linear SDE (38),
--   $$dR_s=R_s\zeta(Z_s,s)(\mu(Z_s)-r)\,ds+R_s\zeta(Z_s,s)\sigma(Z_s)\,dW^1_s+R_{s-}\zeta(Z_s,s)\int_{\mathbb R}\gamma(Z_s,p)\,\tilde N(ds,dp),\qquad R_t=1 .$$
--   Then for every $s\in[t,T]$, almost surely,
--   $$X_s=D+(x-D)\,R_s .$$
--   Equivalently, when $x\neq D$, $R_s=\dfrac{X_s-D}{x-D}$, which is how the paper introduces $R$ in the proof of Theorem 7.
--
--   This representation reduces the terminal wealth of every feedback (37) to the single process $R$. It is what turns the choice of the Lagrange multiplier $c^*(A)$ and of the optimal target $D^*=A^*+c^*(A^*)$ into explicit formulas in $\mathbb E[R_T]$ and $\mathrm{Var}[R_T]$ (Theorem 7, (39), (44)–(45)).
--
--   **Formalization Note** The statement asserts that $X-D$ and $(x-D)R$, which solve the same linear SDE with the same initial value, agree, i.e. uniqueness for (38). The process $R$ is any process satisfying `IsRProcess`; $G=-e^F$ is the solution of (20) in the paper's bounded class.
-- source:
--   B. Li, Z. Liang, L. Pang, Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model, arXiv:2211.14473v2, p. 23, proof of Theorem 7 ("R_s = (X_s - (A+c))/(x - (A+c)) satisfies SDE (38) with an initial value equalling to one"), with (37) on p. 22 and (38) on p. 23

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare

/-- Proof of Theorem 7 (p. 23): for a feedback pair `(π*(D), X)` of (37) in `ℬ_{x,z,t}` and the
solution `R` of (38), `X_s = D + (x − D) R_s` a.s. for every `s ∈ [t, T]`; equivalently
`R_s = (X_s − D)/(x − D)` when `x ≠ D`. -/
theorem rep_37 {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (hP1 : PropOneConditions M) (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G)
    (t : ℝ≥0) (ht : t < M.T) (z : ℝ) (Z : ℝ≥0 → Ω → ℝ) (hZ : M.IsFactor t z Z)
    (x D : ℝ) (π X : ℝ≥0 → Ω → ℝ)
    (hπ : ∀ᵐ ω ∂M.P, ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → π s ω = problem3Strategy M G D Z X s ω)
    (hX : M.AdmB t x Z π X) (R : ℝ≥0 → Ω → ℝ) (hR : IsRProcess M G t Z R) :
    ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ᵐ ω ∂M.P, X s ω = D + (x - D) * R s ω := by sorry

end MonotoneMVJump.Compare
