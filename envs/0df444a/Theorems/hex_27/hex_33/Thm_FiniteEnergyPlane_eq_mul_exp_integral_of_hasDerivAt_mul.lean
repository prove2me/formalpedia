-- Prove2me | Theorems.hex_27.hex_33.Thm_FiniteEnergyPlane_eq_mul_exp_integral_of_hasDerivAt_mul
-- name    : FiniteEnergyPlane.eq_mul_exp_integral_of_hasDerivAt_mul
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T16:10:17.97882+00:00
-- url     : https://prove2.me/theorems/27339446-02df-54f8-a40e-5bc3d1dd7886
-- title:
--   Explicit solution of a scalar linear differential equation f' = d f
-- statement:
--   Let $f,d:\mathbb{R}\to\mathbb{R}$ with $d$ continuous, and suppose $f$ is differentiable everywhere with $f'(s)=d(s)\,f(s)$ for all $s$. Then for every $T\in\mathbb{R}$
--   $$f(T)=f(0)\,\exp\Big(\int_0^T d(s)\,ds\Big).$$
--
--   This is the explicit solution of a scalar linear differential equation. It is used, for example, to compare a quantity transported along a flow (such as the area spanned by the vector field and a transported tangent vector, whose rate of change is the divergence times itself) at two different times.
--
--   **Formalization Note.** The hypothesis is `∀ s, HasDerivAt f (d s * f s) s` and `Continuous d`; the integral is the interval integral `∫ s in 0..T, d s`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, proof of Theorem 2.1 (pp. 179–181)

import Mathlib

namespace FiniteEnergyPlane

/-- Solutions of a scalar linear differential equation: if `f : ℝ → ℝ` satisfies `f' = d · f`
everywhere, with `d` continuous, then `f T = f 0 · exp (∫₀ᵀ d)` for every `T`. -/
theorem eq_mul_exp_integral_of_hasDerivAt_mul {f d : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (d s * f s) s) (hd : Continuous d) (T : ℝ) :
    f T = f 0 * Real.exp (∫ s in (0 : ℝ)..T, d s) := by
  sorry

end FiniteEnergyPlane
