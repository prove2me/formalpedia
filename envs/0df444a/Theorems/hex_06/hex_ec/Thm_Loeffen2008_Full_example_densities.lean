-- Prove2me | Theorems.hex_06.hex_ec.Thm_Loeffen2008_Full_example_densities
-- name    : Loeffen2008.Full.example_densities
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:00:49.880325+00:00
-- url     : https://prove2.me/theorems/06ec0a86-233d-5d44-99ca-226414e531c6
-- title:
--   Section 6: completely monotone example densities
-- statement:
--   Each of the following functions of $x>0$ belongs to $C^\infty(0,\infty)$ and is completely monotone, meaning that $(-1)^nf^{(n)}(x)\geq0$ for every integer $n\geq0$ and every $x>0$.
--
--   1. Stable density: $f(x)=\lambda x^{-1-\alpha}$, where $\lambda>0$ and $0<\alpha<2$.
--   2. Tempered stable density: $f(x)=\lambda x^{-1-\alpha}e^{-\beta x}$, where $\lambda,\beta>0$ and $-1\leq\alpha<2$.
--   3. Weibull density: $f(x)=crx^{r-1}e^{-cx^r}$, where $c>0$ and $0<r<1$.
--   4. Pareto density: $f(x)=\alpha(1+x)^{-\alpha-1}$, where $\alpha>0$.
--   5. Hyperexponential density: $f(x)=\sum_{j=1}^m A_j\beta_j e^{-\beta_j x}$, where $m$ is a nonnegative integer, $A_j,\beta_j>0$ and $\sum_{j=1}^m A_j=1$.
-- source:
--   R. L. Loeffen (2008), https://arxiv.org/pdf/0811.1862, reprint p. 9, Section 6, pp. 9–11, examples from Theorem 3.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.example_densities
    :
    (∀ l α : ℝ, 0 < l → 0 < α → α < 2 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x (-1-α)) (Ioi 0) x)) ∧
    (∀ l α β : ℝ, 0 < l → 0 < β → -1 ≤ α → α < 2 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) x)) ∧
    (∀ c r : ℝ, 0 < c → 0 < r → r < 1 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => c*r*Real.rpow x (r-1)*Real.exp (-c*Real.rpow x r)) (Ioi 0) x)) ∧
    (∀ α : ℝ, 0 < α →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => α*Real.rpow (1+x) (-α-1)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => α*Real.rpow (1+x) (-α-1)) (Ioi 0) x)) ∧
    (∀ (m : ℕ) (A β : Fin m → ℝ), (∀ j, 0 < A j ∧ 0 < β j) →
      (∑ j, A j) = 1 →
      (ContDiffOn ℝ ⊤ (fun x : ℝ => ∑ j, A j * β j * Real.exp (-β j*x)) (Ioi 0) ∧
      ∀ (n : ℕ) (x : ℝ), 0 < x →
        0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n (fun x : ℝ => ∑ j, A j * β j * Real.exp (-β j*x)) (Ioi 0) x)) := by sorry
