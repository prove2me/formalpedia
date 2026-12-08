-- Prove2me | Theorems.hex_32.hex_36.Thm_JencovaRuskai_eq_19
-- name    : JencovaRuskai.eq_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:39.508154+00:00
-- url     : https://prove2.me/theorems/323630f2-d6aa-5de9-b63c-22b45aeb59c7
-- title:
--   Eq. (19): explicit integral representations of $g_p$ for $p\in(0,1)$, $p=1$, $p\in(1,2)$, $p=2$
-- statement:
--   Let $c_p=\sin(p\pi)/\pi$, so that $\int_0^\infty\frac{x^{p-1}}{x+1}dx=\frac{\pi}{\sin p\pi}=\frac1{c_p}$ for $p\in(0,1)$ (Eq. (18)). For every $x>0$:
--   $$g_p(x)=\begin{cases}\frac1{p(1-p)}\Big[x+c_p\int_0^\infty\big(\frac t{x+t}-1\big)t^{p-1}dt\Big]&p\in(0,1)\\ \int_0^\infty\big(\frac{x^2}{x+t}-1+\frac t{x+t}\big)\frac1{1+t}dt&p=1\\ \frac1{p(1-p)}\Big[x-c_{p-1}\int_0^\infty\frac{x^2}{x+t}t^{p-2}dt\Big]&p\in(1,2)\\ \frac12(-x+x^2)&p=2,\end{cases}$$
--   and each integrand is integrable on $(0,\infty)$.
--
--   Differences from the source:
--   - reading: c_p defined by "∫_0^∞ x^{p−1}/(x+1) = π/sin pπ ≡ 1/c_p" (Eq. (18), dx omitted) → c_p = sin(pπ)/π and c_{p−1} = sin((p−1)π)/π; reason: Eq. (18) defines 1/c_p = π/sin(pπ); substituting gives c_p∫(t/(x+t) − 1)t^{p−1}dt = −x^p and c_{p−1}∫x²t^{p−2}/(x+t)dt = x^p, so each line equals g_p(x)
--   - encoding: ∫_0^∞ … dt → Lebesgue integral over Set.Ioi 0, with integrability asserted as a conjunct; reason: the integrals are absolutely convergent; asserting integrability rules out the Bochner default 0
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Eq. (19) (integral representations of g_p), p. 7

import Mathlib
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Eq. (19), p. 7 (PDF 32). Explicit integral representations of
`g_p` (Eq. (5)) for `x > 0`, with `c_p = sin(pπ)/π` as defined by Eq. (18)
(`∫_0^∞ x^{p−1}/(x+1) dx = π/sin(pπ) ≡ 1/c_p`, `p ∈ (0,1)`), so that `c_{p−1} = sin((p−1)π)/π`:
* `p ∈ (0,1)`: `g_p(x) = (1/(p(1−p))) [x + c_p ∫_0^∞ (t/(x+t) − 1) t^{p−1} dt]`;
* `p = 1`: `x log x = ∫_0^∞ (x²/(x+t) − 1 + t/(x+t)) (1/(1+t)) dt`;
* `p ∈ (1,2)`: `g_p(x) = (1/(p(1−p))) [x − c_{p−1} ∫_0^∞ x²/(x+t) t^{p−2} dt]`;
* `p = 2`: `g_2(x) = ½(−x + x²)`.
Each integrand is integrable on `(0, ∞)` (asserted). -/
theorem eq_19 :
    (∀ p : ℝ, 0 < p → p < 1 → ∀ x : ℝ, 0 < x →
      MeasureTheory.IntegrableOn (fun t : ℝ => (t / (x + t) - 1) * t ^ (p - 1)) (Set.Ioi 0) ∧
      gp p x = 1 / (p * (1 - p)) *
        (x + Real.sin (p * Real.pi) / Real.pi *
          ∫ t in Set.Ioi (0 : ℝ), (t / (x + t) - 1) * t ^ (p - 1))) ∧
    (∀ x : ℝ, 0 < x →
      MeasureTheory.IntegrableOn
        (fun t : ℝ => (x ^ 2 / (x + t) - 1 + t / (x + t)) * (1 / (1 + t))) (Set.Ioi 0) ∧
      gp 1 x = ∫ t in Set.Ioi (0 : ℝ), (x ^ 2 / (x + t) - 1 + t / (x + t)) * (1 / (1 + t))) ∧
    (∀ p : ℝ, 1 < p → p < 2 → ∀ x : ℝ, 0 < x →
      MeasureTheory.IntegrableOn (fun t : ℝ => x ^ 2 / (x + t) * t ^ (p - 2)) (Set.Ioi 0) ∧
      gp p x = 1 / (p * (1 - p)) *
        (x - Real.sin ((p - 1) * Real.pi) / Real.pi *
          ∫ t in Set.Ioi (0 : ℝ), x ^ 2 / (x + t) * t ^ (p - 2))) ∧
    (∀ x : ℝ, 0 < x → gp 2 x = 1 / 2 * (-x + x ^ 2)) := by sorry

end JencovaRuskai
