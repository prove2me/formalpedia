-- Prove2me | Theorems.hex_31.hex_4f.Thm_PriorAgnosticAgg_RegCI_fPre_ge
-- name    : PriorAgnosticAgg.RegCI_fPre_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:42:53.576479+00:00
-- url     : https://prove2.me/theorems/314fcca7-8e33-5684-81f9-3fd20cdfc83f
-- title:
--   $f_{\mathrm{pre}}$ on CI structures: $R_{\mathrm{CI}}\ge0.02946$, known state $\ge0.02335$
-- statement:
--   **The precision-weighted average is not robust on conditionally independent structures.** Let $f_{\mathrm{pre}}$ be the precision-weighted average of Section 4.1: for reports $x_1,x_2\in(0,1)$ with precisions $\varphi(x)=\frac1{x(1-x)}$,
--   $$f_{\mathrm{pre}}(x_1,x_2)=\begin{cases}\dfrac{\varphi(x_1)x_1+\varphi(x_2)x_2}{\varphi(x_1)+\varphi(x_2)}, & |x_1-x_2|\le0.4,\\[2ex] \dfrac{\sqrt{\varphi(x_1)}x_1+\sqrt{\varphi(x_2)}x_2}{\sqrt{\varphi(x_1)}+\sqrt{\varphi(x_2)}}, & |x_1-x_2|>0.4,\end{cases}$$
--   with the boundary rules of Arieli et al. (2018). Let $R_{\mathrm{CI}}(f)$ be the worst-case expected squared regret of $f$ against the omniscient Bayesian forecast over all state spaces $\Theta=\{\theta_1\le\theta_2\}\subset[0,1]$, priors and conditionally independent information structures, and let $R_{\mathrm{CI}}^{\{0,1\}}(f)$ be the same with the state space fixed to $\{0,1\}$. Then
--
--   1. $R_{\mathrm{CI}}(f_{\mathrm{pre}})\ge0.02946$;
--   2. $R_{\mathrm{CI}}^{\{0,1\}}(f_{\mathrm{pre}})\ge0.02335$.
--
--   Corollary 4.1 shows that $f_{\mathrm{pre}}$ is minimax-optimal on Blackwell-ordered structures, with value $\frac{5\sqrt5-11}8\approx0.0225$. On conditionally independent structures it does markedly worse. Both bounds exceed the values reported in Table 1 for the paper's CI aggregators, $0.025512$ (Theorem 3.2) and $0.022599$ (Proposition 3.5, known state). So the two information classes call for genuinely different aggregators.
--
--   **Formalization Note** `RegCI` and `Reg fPre (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)` are suprema valued in `EReal`. `fPre` is the platform definition, including the boundary rules.
-- source:
--   arXiv:2604.24517v2, Section 4.1, p. 17 (precision-weighted average f_pre, Corollary 4.1) compared with Table 1 (CI regret 0.025512 of Theorem 3.2, known-state CI regret 0.022599 of Proposition 3.5)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre
universe u

namespace PriorAgnosticAgg
theorem RegCI_fPre_ge :
    ((2946 / 100000 : ℝ) : EReal) ≤ RegCI.{u} fPre ∧
    ((2335 / 100000 : ℝ) : EReal) ≤ Reg.{u} fPre (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
