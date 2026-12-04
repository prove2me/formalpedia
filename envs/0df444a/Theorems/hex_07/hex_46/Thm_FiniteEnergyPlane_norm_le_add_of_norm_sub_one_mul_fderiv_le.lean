-- Prove2me | Theorems.hex_07.hex_46.Thm_FiniteEnergyPlane_norm_le_add_of_norm_sub_one_mul_fderiv_le
-- name    : FiniteEnergyPlane.norm_le_add_of_norm_sub_one_mul_fderiv_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T00:23:15.570226+00:00
-- url     : https://prove2.me/theorems/07463e98-698c-51d5-b868-e7e8c895114f
-- title:
--   Bounds near a boundary point of the disk from boundary bounds and a weighted gradient bound
-- statement:
--   Let $E$ be a real normed space, $r>0$, $\eta\ge0$ and $B\in\mathbb{R}$. Let $f:\mathbb{C}\to E$ be continuous on $\overline{\mathbb{D}}\setminus\{1\}$, differentiable at every $z$ with $|z|<1$ and $|z-1|<r$, and suppose
--   $$|z-1|\,\|Df(z)\|\le\eta\qquad(|z|<1,\ |z-1|<r),$$
--   $$\|f(z)\|\le B\qquad(|z|=1,\ z\ne1,\ |z-1|<r).$$
--   Then
--   $$\|f(z)\|\le B+\pi\eta\qquad\text{for all } z \text{ with } |z|<1,\ |z-1|<r .$$
--
--   Role: a map near a boundary point $1$ of the disk that is bounded on the boundary circle and has a scale-invariant gradient bound $|z-1|\,\|Df\|\le\eta$ stays bounded near $1$. Used for boundary punctures of pseudoholomorphic disks (Hofer 1993, Theorem 32), e.g. with $f$ the $\mathbb{R}$-coordinate of the symplectization.
--
--   **Formalization Note** $\overline{\mathbb{D}}\setminus\{1\}$ is `closedBall 0 1 \ {1}`; $\|Df(z)\|$ is the operator norm of `fderiv ℝ f z`.
-- source:
--   Elementary; used in H. Hofer, Invent. Math. 114 (1993), proof of Theorem 32

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Metric
open scoped Real

/-- Bounds near a boundary point of the unit disk from boundary bounds and a weighted gradient
bound. Let `r > 0`, `η ≥ 0`, and let `f : ℂ → E` be continuous on `D̄ \ {1}`, differentiable at
the points `z` of the open disk with `|z - 1| < r`, with `|z - 1| ‖Df(z)‖ ≤ η` there, and with
`‖f‖ ≤ B` at the points `z ≠ 1` of the unit circle with `|z - 1| < r`. Then `‖f z‖ ≤ B + π η` for
every `z` of the open disk with `|z - 1| < r`. -/
theorem norm_le_add_of_norm_sub_one_mul_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℂ → E) (r η B : ℝ) (hr : 0 < r) (hη : 0 ≤ η)
    (hc : ContinuousOn f (closedBall 0 1 \ {1}))
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r →
      DifferentiableAt ℝ f z ∧ ‖z - 1‖ * ‖fderiv ℝ f z‖ ≤ η)
    (hB : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → ‖z - 1‖ < r → ‖f z‖ ≤ B) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < r → ‖f z‖ ≤ B + π * η := by
  sorry

end FiniteEnergyPlane
