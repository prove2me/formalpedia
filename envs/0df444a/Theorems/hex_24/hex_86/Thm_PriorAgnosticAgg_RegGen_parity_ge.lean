-- Prove2me | Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
-- name    : PriorAgnosticAgg.RegGen_parity_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:02:57.835944+00:00
-- url     : https://prove2.me/theorems/24867440-3101-5d92-a84d-82b73dccd790
-- title:
--   Regret lower bounds from parity information structures
-- statement:
--   **Parity structures give explicit lower bounds on general-structure regret.** Let $R_{\{0,1\}}(f)$ be the worst-case regret of an aggregation function $f$ over information structures with state space $\{0,1\}$, and let $R_{\mathrm{Gen}}(f)\ge R_{\{0,1\}}(f)$ be the worst case over all binary-state structures (Section 4.2).
--
--   Each expert receives a binary signal, low ($L$) or high ($H$). The signal profiles $LL, LH, HL, HH$ have probabilities $a, b, b, c$, where $a,b,c\ge0$ and $a+2b+c=1$. The two signals together determine the state, in one of two ways.
--
--   1. **Anti-coordination** (the state is $1$ iff the signals disagree). Each expert reports $x_L=\frac{b}{a+b}$ after $L$ and $x_H=\frac{b}{b+c}$ after $H$. For every $f$,
--   $$R_{\{0,1\}}(f),\;R_{\mathrm{Gen}}(f)\;\ge\;a\,f(x_L,x_L)^2+b\bigl(1-f(x_L,x_H)\bigr)^2+b\bigl(1-f(x_H,x_L)\bigr)^2+c\,f(x_H,x_H)^2 .$$
--   2. **Coordination** (the state is $1$ iff the signals agree). The reports are $y_L=\frac{a}{a+b}$ and $y_H=\frac{c}{b+c}$. For every $f$,
--   $$R_{\{0,1\}}(f),\;R_{\mathrm{Gen}}(f)\;\ge\;a\bigl(1-f(y_L,y_L)\bigr)^2+b\,f(y_L,y_H)^2+b\,f(y_H,y_L)^2+c\bigl(1-f(y_H,y_H)\bigr)^2 .$$
--
--   These four-point structures generalize the XOR structure behind the diagonal bound (the case $a=c$). They are the extremal structures found by a linear program for aggregators that move away from both reports. For example, they show that the minimum and maximum of the two reports are not general-minimax.
--
--   **Formalization Note** With Lean's convention $x/0=0$, the statement needs no positivity assumptions: a report formula with a vanishing denominator only appears in terms of weight $0$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4; generalizes the XOR-type structure used for the lower bound

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_parity_ge (f : ℝ → ℝ → ℝ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + 2 * b + c = 1) :
    ((a * f (b / (a + b)) (b / (a + b)) ^ 2 + b * (1 - f (b / (a + b)) (b / (c + b))) ^ 2
        + b * (1 - f (b / (c + b)) (b / (a + b))) ^ 2 + c * f (b / (c + b)) (b / (c + b)) ^ 2 : ℝ)
        : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((a * f (b / (a + b)) (b / (a + b)) ^ 2 + b * (1 - f (b / (a + b)) (b / (c + b))) ^ 2
        + b * (1 - f (b / (c + b)) (b / (a + b))) ^ 2 + c * f (b / (c + b)) (b / (c + b)) ^ 2 : ℝ)
        : EReal) ≤ RegGen.{u} f ∧
    ((a * (1 - f (a / (b + a)) (a / (b + a))) ^ 2 + b * f (a / (b + a)) (c / (b + c)) ^ 2
        + b * f (c / (b + c)) (a / (b + a)) ^ 2 + c * (1 - f (c / (b + c)) (c / (b + c))) ^ 2 : ℝ)
        : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((a * (1 - f (a / (b + a)) (a / (b + a))) ^ 2 + b * f (a / (b + a)) (c / (b + c)) ^ 2
        + b * f (c / (b + c)) (a / (b + a)) ^ 2 + c * (1 - f (c / (b + c)) (c / (b + c))) ^ 2 : ℝ)
        : EReal) ≤ RegGen.{u} f := by sorry
end PriorAgnosticAgg
