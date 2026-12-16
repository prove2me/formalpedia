-- Prove2me | Theorems.hex_07.hex_14.Thm_Nemytskii_norm_fderiv_sub_le_and_norm_sub_sub_fderiv_le
-- name    : Nemytskii.norm_fderiv_sub_le_and_norm_sub_sub_fderiv_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-16T11:11:22.966598+00:00
-- url     : https://prove2.me/theorems/0714c876-1411-5461-85a1-ad37eaa05412
-- title:
--   Lipschitz derivative and quadratic Taylor bound from a bound on D²f
-- statement:
--   Let $E, F$ be real normed spaces, $s \subseteq E$ open and convex, and $f : E \to F$ of class $C^2$ on $s$ with $\|D^2 f(x)\| \le M$ for $x \in s$. Then for all $x, y \in s$,
--   $$\|Df(y) - Df(x)\| \le M\|y - x\| \quad\text{and}\quad \|f(y) - f(x) - Df(x)(y-x)\| \le M\|y-x\|^2 .$$
--
--   **Role.** The basic Lipschitz and second-order Taylor estimates used for remainder bounds of nonlinear operators.
--
--   **Formalization Note.** $D^2 f$ is `iteratedFDeriv ℝ 2 f` and $Df$ is `fderiv ℝ f`.
-- source:
--   Standard calculus in normed spaces (mean value inequality, Taylor's formula)

import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

namespace Nemytskii

/-- **Lipschitz derivative and quadratic Taylor bound.** Let `f` be `C²` on an open convex set `s`
of a real normed space, with `‖D² f‖ ≤ M` on `s`. Then for `x, y ∈ s`,
`‖Df(y) - Df(x)‖ ≤ M ‖y - x‖` and `‖f y - f x - Df(x)(y - x)‖ ≤ M ‖y - x‖²`. -/
theorem norm_fderiv_sub_le_and_norm_sub_sub_fderiv_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} (hs : IsOpen s)
    (hc : Convex ℝ s) {f : E → F} (hf : ContDiffOn ℝ 2 f s) {M : ℝ}
    (hM : ∀ x ∈ s, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ M * ‖y - x‖ ∧
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  sorry

end Nemytskii
