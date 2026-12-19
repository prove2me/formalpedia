-- Prove2me | Theorems.hex_2f.hex_d8.Thm_PriorAgnosticAgg_RegGen_diag_band_sharp
-- name    : PriorAgnosticAgg.RegGen_diag_band_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:15:11.066645+00:00
-- url     : https://prove2.me/theorems/2fd8e31a-8904-5ffc-94b4-35b53af73aac
-- title:
--   The diagonal band is sharp: $\min\{1,\max\{0,x_1+x_2-\tfrac12\}\}$ is minimax and attains it
-- statement:
--   **The diagonal band is sharp: an aggressive minimax aggregator.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). Every $f$ satisfies the diagonal lower bound
--   $$R_{\mathrm{Gen}}(f)\ \ge\ \bigl(f(x,x)-x\bigr)^2+x(1-x)\qquad(0<x<1).$$
--   Hence every minimax aggregator has $|f(x,x)-x|\le|x-\tfrac12|$: on the diagonal it lies between $\tfrac12$ and $2x-\tfrac12$.
--
--   This band is attained. The clipped aggregator
--   $$f^*(x_1,x_2)=\min\bigl\{1,\ \max\{0,\ x_1+x_2-\tfrac12\}\bigr\}$$
--   satisfies:
--
--   1. $R_{\mathrm{Gen}}(f^*)=\tfrac14$;
--   2. $f^*(x,x)=\min\{1,\max\{0,2x-\tfrac12\}\}$ for every $x$;
--   3. $\bigl(f^*(x,x)-x\bigr)^2+x(1-x)=\tfrac14$ for every $x\in[\tfrac14,\tfrac34]$.
--
--   So $f^*$ sits on the outer edge of the band, and the diagonal lower bound is tight for $f^*$ along a whole interval. The constant $\tfrac12$ sits on the inner edge. Minimax aggregators can therefore be very aggressive: when both experts report $\tfrac34$, $f^*$ reports certainty.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_diag_band_sharp :
    RegGen.{u} (fun x₁ x₂ => min 1 (max 0 (x₁ + x₂ - 1 / 2))) = ((1 / 4 : ℝ) : EReal) ∧
    (∀ x : ℝ, min 1 (max 0 (x + x - 1 / 2)) = min 1 (max 0 (2 * x - 1 / 2))) ∧
    (∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      (min 1 (max 0 (x + x - 1 / 2)) - x) ^ 2 + x * (1 - x) = 1 / 4) := by sorry
end PriorAgnosticAgg
