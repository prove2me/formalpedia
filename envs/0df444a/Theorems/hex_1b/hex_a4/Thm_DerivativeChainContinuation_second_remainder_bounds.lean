-- Prove2me | Theorems.hex_1b.hex_a4.Thm_DerivativeChainContinuation_second_remainder_bounds
-- name    : DerivativeChainContinuation.second_remainder_bounds
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:53:27.130751+00:00
-- url     : https://prove2.me/theorems/1ba4674a-e49f-4875-97d7-b53bbcba21d1
-- title:
--   Second remainder bounds
-- statement:
--   For each natural number $k$, write $I_k=\{0,\ldots,k-1\}$, with $I_0=\varnothing$. Let $f\colon \bigl(\mathbb C\longrightarrow \mathbb C\bigr)$, $R\in \mathbb R$, $M\in \mathbb R$. Assume
--
--   $$
--   \begin{aligned}
--   &\left(0 < R\right)\\
--   &\operatorname{DifferentiableOn}\!\left(\mathbb C, f, B(0,R)\right)\\
--   &\forall t\in \mathbb C,\quad \bigl(\left(\left\|t\right\| < R\right)\Longrightarrow \left(\left\|f\!\left(t\right)\right\| \le M\right)\bigr)\\
--   &\forall x\in \mathbb R,\quad \bigl(\left(\left|x\right| < R\right)\Longrightarrow \left(\operatorname{Im}\left(f\!\left(x\right)\right) = 0\right)\bigr)
--   \end{aligned}
--   $$
--
--   Then
--
--   $$
--   \left(\operatorname{DifferentiableOn}\!\left(\mathbb C, \operatorname{secondHolomorphicRemainder}\!\left(f\right), B(0,R)\right) \land \left(\forall t_{1}\in \mathbb C,\quad \bigl(\left(\left\|t_{1}\right\| < R\right)\Longrightarrow \left(\left\|\operatorname{secondHolomorphicRemainder}\!\left(f, t_{1}\right)\right\| \le \frac{\left(4 \, M\right)}{\left(R\right)^{2}}\right)\bigr) \land \forall x_{1}\in \mathbb R,\quad \bigl(\left(\left|x_{1}\right| < R\right)\Longrightarrow \left(\operatorname{Im}\left(\operatorname{secondHolomorphicRemainder}\!\left(f, x_{1}\right)\right) = 0\right)\bigr)\right)\right)
--   $$
--
--   The named functions `DerivativeChainContinuation.secondHolomorphicRemainder` retain their exact imported definitions. This support result supplies the stated analytic or algebraic identity, bound, or witness used by the later selected-step construction. The proof combines the earlier lemmas listed in the theorem dependencies with the exact hypotheses displayed above.
-- source:
--   https://github.com/Amal-David/derivative-chain-prize/blob/21d2a2ac5cd4b4e6263cbc715dd5f925427fc976/continuation_formal/Source/HolomorphicSecondRemainder.lean#L17-L52

import Mathlib
import Definitions.hex_74.hex_01.Def_DerivativeChainContinuation_HolomorphicSecondRemainder
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators

theorem DerivativeChainContinuation.second_remainder_bounds (f : ℂ → ℂ) (R M : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hb : ∀ t : ℂ,‖t‖ < R → ‖f t‖ ≤ M)
    (hreal : ∀ x : ℝ,|x| < R → (f (x:ℂ)).im=0) :
    DifferentiableOn ℂ (secondHolomorphicRemainder f) (Metric.ball 0 R) ∧
      (∀ t : ℂ,‖t‖ < R → ‖secondHolomorphicRemainder f t‖ ≤ 4*M/R^2) ∧
      (∀ x : ℝ,|x| < R → (secondHolomorphicRemainder f (x:ℂ)).im=0) := by sorry
