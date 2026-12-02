-- Prove2me | Theorems.hex_3b.hex_7c.Thm_GPhNGIDiffusion_OccupationCLT_hyperplane_time_null
-- name    : GPhNGIDiffusion.OccupationCLT.hyperplane_time_null
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:15:47.305736+00:00
-- url     : https://prove2.me/theorems/3b7c9480-e666-550d-80ab-5e94eb90de14
-- title:
--   Zero occupation time of the hyperplane $e'x=0$
-- statement:
--   Let $X^x$ be the limiting diffusion (1.1) started at $x\in\mathbb R^d$, driven by the standard Brownian motion $B$ on $(\Omega,\mathcal F,\mathbb P)$, and let $e'y=y_1+\dots+y_d$. Then for every $x$, almost surely,
--   $$\mathrm{Leb}\big\{r\ge0:\ e'X^x_r=0\big\}=0 .$$
--
--   In words, the diffusion spends zero Lebesgue time on the hyperplane $\{e'y=0\}$, where the drift $g$ fails to be differentiable. In the paper this is the claim $\mathbb P(N)=0$ in the proof of Lemma 3.5: since $\mathbf 1_{\{y=0\}}\le w_\epsilon(y)=(1-y^2/\epsilon^2)\mathbf 1_{\{|y|\le\epsilon\}}$, Proposition 3.7 gives $\mathbb E\int_0^T\mathbf 1_{\{e'X^x_s=0\}}ds\le\mathbb E L^{\epsilon,x}_T\le C\epsilon e^{cT}(1+|x|)(1+T)$ for every $\epsilon>0$. It is what makes $\nabla\tilde g(X^x_r)$ the correct limit of $\nabla g_\epsilon(X^{\epsilon,x}_r)$ for almost every time $r$, and hence drives the convergence of the Jacobian flows in Lemma 3.5.
--
--   **Formalization Note** Time is indexed by $\mathbb R_{\ge0}$ in Lean, so the path is evaluated at `r.toNNReal` for real $r\ge0$.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1, Appendix, proof of Lemma 3.5 (pp. 32-33): claim P(N)=0 and display E int_0^T 1{e'X_s=0} ds = 0, via Proposition 3.7

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

/-- Zero occupation time of the hyperplane `e′x = 0` (proof of Lemma 3.5, pp. 32–33, consequence
of Proposition 3.7): for every starting point `x`, almost surely the set of times `r ≥ 0` with
`e′X^x_r = 0` has Lebesgue measure zero. -/
theorem hyperplane_time_null {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x : E d) :
    ∀ᵐ ω ∂P, volume {r : ℝ | 0 ≤ r ∧ eDot (X x r.toNNReal ω) = 0} = 0 := by sorry

end GPhNGIDiffusion.OccupationCLT
