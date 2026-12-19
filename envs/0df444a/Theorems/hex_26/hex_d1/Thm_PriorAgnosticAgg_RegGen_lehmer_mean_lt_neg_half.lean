-- Prove2me | Theorems.hex_26.hex_d1.Thm_PriorAgnosticAgg_RegGen_lehmer_mean_lt_neg_half
-- name    : PriorAgnosticAgg.RegGen_lehmer_mean_lt_neg_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:09:10.171251+00:00
-- url     : https://prove2.me/theorems/26d1a585-8bc6-58bd-b387-0c8bf6af5c2f
-- title:
--   Lehmer means $L_p$, $p<-1/2$, are not general-minimax
-- statement:
--   **Lehmer means $L_p$ with $p<-\tfrac12$ are not general-minimax.** For reports $x_1,x_2\in(0,1]$ the Lehmer mean is
--   $$L_p(x_1,x_2)=\frac{x_1^{p}+x_2^{p}}{x_1^{p-1}+x_2^{p-1}} .$$
--   When a report is $0$, set $L_p=0$ for $p<1$ (and use the conventions $L_1=\frac{x_1+x_2}2$, $L_p=\max(x_1,x_2)$ for $p>1$). For every $p<-\tfrac12$,
--   $$R_{\mathrm{Gen}}(L_p)>\tfrac14 .$$
--   Here $R_{\mathrm{Gen}}$ is the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2), and $\tfrac14$ is its minimax value (Corollary 4.2).
--
--   Combined with the minimaxity of $L_p$ for $-\tfrac12\le p\le1$, this shows that the lower threshold $-\tfrac12$ is exact.
--
--   **Formalization Note** The aggregator is the same `let`-bound function as in the earlier Lehmer-mean theorems.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_lehmer_mean_lt_neg_half (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    p < -1/2 → ((1 / 4 : ℝ) : EReal) < RegGen.{u} L := by sorry
end PriorAgnosticAgg
