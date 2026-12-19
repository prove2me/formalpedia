-- Prove2me | Theorems.hex_16.hex_d6.Thm_PriorAgnosticAgg_Reg01_power_mean_iff
-- name    : PriorAgnosticAgg.Reg01_power_mean_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:59:22.411481+00:00
-- url     : https://prove2.me/theorems/16d61c25-b994-5c9f-a548-f8d376fa89e2
-- title:
--   Power means, states $\{0,1\}$: $\mathrm{Reg}(M_p)=1/4$ iff $-2\le p\le4$
-- statement:
--   **Power means with known states $\{0,1\}$: exact minimax window.** Restrict the state space to $\Theta=\{0,1\}$, so the state is the binary event itself, but allow arbitrary (possibly correlated) information structures. Let $\mathrm{Reg}_{\{0,1\}}(f)$ be the worst-case regret of an aggregation function $f$ over this class.
--
--   By the hard instance in the lower-bound proof of Corollary 4.2, every $f$ has $\mathrm{Reg}_{\{0,1\}}(f)\ge\tfrac14$: the source's Arieli et al. instance already uses $\Theta=\{0,1\}$. The constant forecast $\tfrac12$ attains $\tfrac14$.
--
--   For a real exponent $p$, let $M_p$ be the power mean of the two reports:
--   $$M_p(x_1,x_2)=\Bigl(\frac{x_1^p+x_2^p}{2}\Bigr)^{1/p}\quad(p\neq0),\qquad M_0(x_1,x_2)=\sqrt{x_1x_2},$$
--   with $M_p=0$ when a report is $0$ and $p<0$. Then
--   $$\mathrm{Reg}_{\{0,1\}}(M_p)=\tfrac14\iff -2\le p\le 4 .$$
--
--   So the window of minimax power means on general structures, $[-2,4]$, does not shrink when the state space is fixed to $\{0,1\}$: the hard instances outside the window are already $\{0,1\}$-valued.
--
--   **Formalization Note.** $\mathrm{Reg}_{\{0,1\}}$ is `Reg f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)`. The three cases $p=0$, $p>0$, $p<0$ are written as one `if`-expression, as in `RegGen_power_mean_iff`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4 (lower bound via Theta = {0,1})

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg01_power_mean_iff (p : ℝ) :
    Reg.{u} (fun x₁ x₂ =>
        if p = 0 then Real.sqrt (x₁ * x₂)
        else if 0 < p then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)
        else if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)
      = ((1 / 4 : ℝ) : EReal) ↔ -2 ≤ p ∧ p ≤ 4 := by sorry
end PriorAgnosticAgg
