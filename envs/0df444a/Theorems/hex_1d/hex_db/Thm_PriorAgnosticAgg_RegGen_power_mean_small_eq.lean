-- Prove2me | Theorems.hex_1d.hex_db.Thm_PriorAgnosticAgg_RegGen_power_mean_small_eq
-- name    : PriorAgnosticAgg.RegGen_power_mean_small_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:28:45.910795+00:00
-- url     : https://prove2.me/theorems/1ddb296d-6abf-5a86-b489-e41ed83e3681
-- title:
--   Power means $M_p$, $p\in(0,1]$, are general-minimax: $R_{\mathrm{Gen}}(M_p)=\tfrac14$
-- statement:
--   **Power means of order $p\in(0,1]$ are general-minimax.** For $p>0$ let
--   $$M_p(x_1,x_2)=\Bigl(\frac{x_1^p+x_2^p}{2}\Bigr)^{1/p}$$
--   be the power mean of the two experts' forecasts. Let $R_{\mathrm{Gen}}(f)$ be the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2); its minimax value is $\tfrac14$ (Corollary 4.2). Then for every $p\in(0,1]$
--   $$R_{\mathrm{Gen}}(M_p)=\frac14 .$$
--
--   This fills the gap between the geometric mean (the limit $p\to0$) and simple averaging ($p=1$). With the companion result for $p\in[1,3]$, every power mean of order $p\in(0,3]$ attains the minimax value on general structures.
--
--   **Formalization Note** The power is `Real.rpow`, applied only to nonnegative arguments here.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 19, minimax value 1/4 on general structures)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_power_mean_small_eq (p : ℝ) (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
