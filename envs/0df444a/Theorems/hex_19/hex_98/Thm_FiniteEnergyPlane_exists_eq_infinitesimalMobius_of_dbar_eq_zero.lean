-- Prove2me | Theorems.hex_19.hex_98.Thm_FiniteEnergyPlane_exists_eq_infinitesimalMobius_of_dbar_eq_zero
-- name    : FiniteEnergyPlane.exists_eq_infinitesimalMobius_of_dbar_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-07T18:01:28.136504+00:00
-- url     : https://prove2.me/theorems/19983a85-9596-58a9-9e1d-c77339d36646
-- title:
--   Holomorphic disk maps with tangent boundary values are infinitesimal Möbius fields
-- statement:
--   Let $w:\mathbb{C}\to\mathbb{C}$ be smooth on the closed unit disk $\bar D$, holomorphic on the open disk $D$ (that is, $\partial_s w + i\,\partial_t w = 0$ there), and tangent to the unit circle on the boundary: for every $t\in\mathbb{R}$ there is $r\in\mathbb{R}$ with
--   $$w(e^{2\pi i t}) = r\, i e^{2\pi i t}.$$
--   Then there are $a_0,a_1,a_2\in\mathbb{R}$ with
--   $$w(z) = a_0\,(1-z^2) + a_1\, i(1+z^2) + a_2\, i z\qquad\text{for all } z\in\bar D.$$
--
--   Role: these three fields are the infinitesimal automorphisms of the disk (the Lie algebra of the Möbius group). The statement identifies them as all holomorphic vector fields on $\bar D$ tangent to the boundary circle; it is the tangential part of the kernel of the linearized Cauchy–Riemann operator at an embedded holomorphic disk.
--
--   **Formalization Note** $\partial_s w(z)$ is `ds w z = fderiv ℝ w z 1`, $\partial_t w(z)$ is `dt w z = fderiv ℝ w z I`, $e^{2\pi it}$ is `ccwLoop 1 t`, and smoothness is `ContDiffOn ℝ ∞ w (closedBall 0 1)`.
-- source:
--   Hofer (1993), Invent. Math. 114, Section 3 (infinitesimal automorphisms of the disk)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Let `w : ℂ → ℂ` be smooth on the closed unit disk, holomorphic on the open disk
(`∂ₛw + i ∂ₜw = 0`), with boundary values tangent to the circle: `w(e^{2πit}) ∈ ℝ · i e^{2πit}` for
all `t`. Then `w` is, on the closed disk, a real linear combination of `1 - z²`, `i (1 + z²)` and `i z`. -/
theorem exists_eq_infinitesimalMobius_of_dbar_eq_zero (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (hdbar : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z = 0)
    (hb : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • (Complex.I * ccwLoop 1 t)) :
    ∃ a : Fin 3 → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, w z = a 0 • (1 - z ^ 2) +
      a 1 • (Complex.I * (1 + z ^ 2)) + a 2 • (Complex.I * z) := by
  sorry

end FiniteEnergyPlane
