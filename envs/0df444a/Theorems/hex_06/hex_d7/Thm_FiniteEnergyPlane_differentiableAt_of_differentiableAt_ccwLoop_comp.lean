-- Prove2me | Theorems.hex_06.hex_d7.Thm_FiniteEnergyPlane_differentiableAt_of_differentiableAt_ccwLoop_comp
-- name    : FiniteEnergyPlane.differentiableAt_of_differentiableAt_ccwLoop_comp
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T16:10:14.089519+00:00
-- url     : https://prove2.me/theorems/06d702ac-71be-5092-adec-b2b4f1e182cf
-- title:
--   A continuous angle function is differentiable wherever the point it describes on the unit circle is
-- statement:
--   Let $L:\mathbb{R}\to\mathbb{R}$ be continuous at a point $t$, and suppose that the curve $s\mapsto e^{2\pi i L(s)}$ on the unit circle is differentiable at $t$. Then $L$ is differentiable at $t$.
--
--   In other words, a continuous angle (lift) of a curve on the unit circle inherits differentiability from the curve, pointwise. This is used to differentiate the angle of a point moving on the unit circle, for instance the exit point of a leaf of a foliation of the disk, when only its position on the circle is known to be differentiable.
--
--   **Formalization Note.** The point on the circle is `ccwLoop 1 (L s)` $=e^{2\pi i L(s)}$; continuity is `ContinuousAt L t` and differentiability is `DifferentiableAt ℝ` at `t`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, proof of Theorem 2.1 (pp. 179–181)

import Mathlib
import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- An angle function that is continuous at `t` is differentiable at `t` as soon as the point it
describes on the unit circle is: if `L : ℝ → ℝ` is continuous at `t` and `s ↦ e^{2πi L(s)}` is
differentiable at `t`, then `L` is differentiable at `t`. -/
theorem differentiableAt_of_differentiableAt_ccwLoop_comp {L : ℝ → ℝ} {t : ℝ}
    (hL : ContinuousAt L t) (hd : DifferentiableAt ℝ (fun s => ccwLoop 1 (L s)) t) :
    DifferentiableAt ℝ L t := by
  sorry

end FiniteEnergyPlane
