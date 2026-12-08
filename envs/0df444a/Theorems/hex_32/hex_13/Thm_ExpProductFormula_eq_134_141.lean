-- Prove2me | Theorems.hex_32.hex_13.Thm_ExpProductFormula_eq_134_141
-- name    : ExpProductFormula.eq_134_141
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:14.779927+00:00
-- url     : https://prove2.me/theorems/3213de67-a672-5c55-9cef-957cbe8642a6
-- title:
--   Eqs. (134)–(141): e^{(x/2)γσˣ}e^{xσᶻ}e^{(x/2)γσˣ} = e^{x[σᶻ + γ(x coth x)σˣ + O(γ²)]} (corrected: a₀ = 2, not 1, in (135))
-- statement:
--   (a) For every real $x$, as $\gamma\to0$, $e^{\frac x2\gamma\sigma^x}e^{x\sigma^z}e^{\frac x2\gamma\sigma^x}=e^{x[\sigma^z+\gamma(x\coth x)\sigma^x]}+O(\gamma^2)$, entrywise ($x\coth x:=1$ at $x=0$) (141). (b) The even function $x\frac{1+e^{-x}}{1-e^{-x}}=\sum_na_nx^n$ (value $2$ at $0$; series convergent for $|x|<2\pi$) has $a_0=2$ and $a_n=0$ for odd $n$, and for $|x|<\pi$, $C_1(x)=\frac12\sum_na_nx^n\delta_{\sigma^z}^n\sigma^x=\frac12\sum_na_n(2x)^n\sigma^x=(x\coth x)\sigma^x$ ((134), (140)). (c) The function of (135) is even and tends to $2$ at $0$. (d) $x\coth x\to1$ as $x\to0$ and $x\coth x-|x|\to0$ as $|x|\to\infty$ ($x\coth x\simeq1$ for small $x$, $\simeq x$ for large $x$).
--
--   Differences from the source:
--   - correction: (135) "with a₀ = 1" → a₀ = 2; reason: x(1 + e^{−x})/(1 − e^{−x}) → 2 as x → 0; with a₀ = 1, (134) would give C₁(0) = σˣ/2, contradicting (140)–(141), which give C₁(0) = σˣ; the final result (141) is unaffected
--   - encoding: remainder inside the exponent, e^{X(x) + O(x^k)} → product form e^{X(x)} + O(x^k), as Asymptotics.IsBigO at 𝓝 0 against x^k; reason: X(x) → X(0) and exp is a local diffeomorphism near X(0) with locally Lipschitz inverse, so both forms are equivalent
--   - encoding: O(γ²) for 2 × 2 matrices → each matrix entry of the difference is O(γ²); reason: all norms on 2 × 2 matrices are equivalent
--   - reading: x coth x ≃ 1 for small x and ≃ x for large x → limits x coth x → 1 (x → 0) and x coth x − |x| → 0 (|x| → ∞); reason: x coth x is even, so "≃ x" means ≃ |x|
--   - reading: Taylor expansion (135), radius unstated → HasSum for |x| < 2π, and the C₁ series for |x| < π; reason: the poles of coth(x/2) are at ±2πi
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (134)–(141), p. 17

import Mathlib
import Definitions.hex_4b.hex_80.Def_ExpProductFormula_Spin

set_option autoImplicit false

open NormedSpace Filter Asymptotics Topology

namespace ExpProductFormula

/-- Eqs. (134)–(141) (arXiv:math-ph/0506007v1, p. 17; corrected: `a₀ = 2`, not `1`, in the
Taylor expansion (135)). Perturbational composition for the Pauli matrices.
(a) (Eq. (141)) For every real `x`, as `γ → 0`,
`e^{(x/2)γσˣ} e^{xσᶻ} e^{(x/2)γσˣ} = e^{x[σᶻ + γ(x coth x)σˣ]} + O(γ²)`
(`x coth x` read as `1` at `x = 0`), entrywise
(every matrix entry of the difference is `O(γ²)`; all norms on `2 × 2` matrices are equivalent).
(b) (Eqs. (134)–(135), (139)–(140)) The even function `x(1 + e^{−x})/(1 − e^{−x}) = ∑ aₙxⁿ`
(value `2` at `x = 0`, radius `2π`) has `a₀ = 2` and `aₙ = 0` for odd `n`, and for `|x| < π`
`C₁(x) = (1/2) ∑ₙ aₙ xⁿ δ_{σᶻ}ⁿ σˣ = (1/2) ∑ₙ aₙ (2x)ⁿ σˣ = (x coth x) σˣ`.
(c) The function of (135) is even and tends to `2` at `0` (whence `a₀ = 2`).
(d) `x coth x ≃ 1` for small `x` and `x coth x ≃ |x|` for large `|x|`:
`x coth x → 1` as `x → 0` and `x coth x − |x| → 0` as `|x| → ∞`. -/
theorem eq_134_141 :
    (∀ (x : ℝ) (i j : Fin 2),
      (fun γ : ℝ => (exp ((x / 2 * γ) • sigmaX) * exp (x • sigmaZ) * exp ((x / 2 * γ) • sigmaX) -
          exp (x • (sigmaZ + (γ * xCothX x) • sigmaX))) i j)
        =O[𝓝 0] fun γ => γ ^ 2) ∧
    (∃ a : ℕ → ℝ, a 0 = 2 ∧ (∀ n : ℕ, Odd n → a n = 0) ∧
      (∀ x : ℝ, |x| < 2 * Real.pi → HasSum (fun n => a n * x ^ n) (evenFun x)) ∧
      (∀ x : ℝ, |x| < Real.pi →
        HasSum (fun n => ((1 / 2 * a n * x ^ n : ℝ) : ℂ) •
            (fun M : Matrix (Fin 2) (Fin 2) ℂ => sigmaZ * M - M * sigmaZ)^[n] sigmaX)
          (((xCothX x : ℝ) : ℂ) • sigmaX)) ∧
      ∀ x : ℝ, |x| < Real.pi →
        HasSum (fun n => 1 / 2 * a n * (2 * x) ^ n) (xCothX x)) ∧
    (∀ x : ℝ, evenFun (-x) = evenFun x) ∧
    Tendsto (fun x : ℝ => x * (1 + Real.exp (-x)) / (1 - Real.exp (-x))) (𝓝[≠] 0) (𝓝 2) ∧
    Tendsto xCothX (𝓝 0) (𝓝 1) ∧
    Tendsto (fun x : ℝ => xCothX x - |x|) (cocompact ℝ) (𝓝 0) := by sorry

end ExpProductFormula
