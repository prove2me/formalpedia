-- Prove2me | Theorems.hex_3f.hex_49.Thm_PriorAgnosticAgg_RegGen_power_mean_eq
-- name    : PriorAgnosticAgg.RegGen_power_mean_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:22:49.829154+00:00
-- url     : https://prove2.me/theorems/3f497156-6dd5-5f1b-9be2-60c25b798dc1
-- title:
--   Power means $M_p$, $p\in[1,3]$, are general-minimax: $R_{\mathrm{Gen}}(M_p)=\tfrac14$
-- statement:
--   **Power means of order $p\in[1,3]$ are general-minimax.** For $p\ge1$ let
--   $$M_p(x_1,x_2)=\Bigl(\frac{x_1^p+x_2^p}{2}\Bigr)^{1/p}$$
--   be the power mean of the two experts' forecasts ($M_1$ is simple averaging, $M_2$ the quadratic mean, $M_3$ the cubic mean). Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2); its minimax value is $\tfrac14$ (Corollary 4.2). Then for every $p\in[1,3]$
--   $$R_{\mathrm{Gen}}(M_p)=\frac14 .$$
--
--   Together with the geometric mean ($p=0$, proved separately) this exhibits a continuum of symmetric, non-linear general-minimax aggregators. Grid computations suggest the range extends to about $p\in[-2,4]$ but not to $p=6$ or to $\max(x_1,x_2)$ (worst-case regret $\approx0.301$).
--
--   **Formalization Note** The power is `Real.rpow`, applied only to nonnegative arguments here.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 19, minimax value 1/4 on general structures)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_power_mean_eq (p : ℝ) (hp : p ∈ Set.Icc (1:ℝ) 3) :
    RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
