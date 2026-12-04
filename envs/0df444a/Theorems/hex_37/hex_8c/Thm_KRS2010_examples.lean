-- Prove2me | Theorems.hex_37.hex_8c.Thm_KRS2010_examples
-- name    : KRS2010.examples
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:33:02.862133+00:00
-- url     : https://prove2.me/theorems/378cb4a9-7061-5423-8a71-bbf16d372563
-- title:
--   Section 3: log-convex densities outside the completely monotone class
-- statement:
--   For $0<\lambda_2<\lambda_1<2$ define $p(x)=x^{-1-\lambda_1}$ for $0<x<1$ and $p(x)=x^{-1-\lambda_2}$ for $x\ge1$. For $0<\lambda<1$, put $\alpha=1/(1-\lambda)$ and define $r(x)=e^{2-x}$ for $0<x<\alpha$ and $r(x)=e^{1-\lambda x}$ for $x\ge\alpha$. Both densities are log-convex and nonincreasing, and each satisfies $\int_0^\infty(1\wedge x^2)f(x)\,dx<\infty$. The first is not differentiable at $1$ and the second is not differentiable at $\alpha$. Hence neither is completely monotone.
-- source:
--   Kyprianou, Rivero and Song (2010), J. Theor. Probab. 23, 547–564, DOI:10.1007/s10959-009-0220-z. https://rsong.web.illinois.edu/pages/scale.pdf p. 556, Section 3: log-convex densities outside the completely monotone class.

import Definitions.hex_b6.hex_df.Def_KRS2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KRS2010.examples
 :
    (∀ l₁ l₂ : ℝ, 0 < l₂ → l₂ < l₁ → l₁ < 2 → (KRS2010.LogConvexPositive (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) ∧
      AntitoneOn (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) (Ioi 0) ∧
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (x^2) * (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) x)) < ⊤ ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => if x < 1 then Real.rpow x (-1-l₁) else Real.rpow x (-1-l₂)) (1))) ∧
      (∀ l : ℝ, 0 < l → l < 1 → (KRS2010.LogConvexPositive (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) ∧
      AntitoneOn (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) (Ioi 0) ∧
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (x^2) * (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) x)) < ⊤ ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => if x < 1/(1-l) then Real.exp (2-x) else Real.exp (1-l*x)) (1/(1-l)))) := by sorry
