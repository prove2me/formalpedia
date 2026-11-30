-- Prove2me | solution 1 for BallTrial.character_ball
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T08:21:22.367399+00:00
-- url     : https://prove2.me/submissions/0621892a-c74b-4eca-8f42-dc75e7ac1371

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

open Set Complex


namespace BallTrial

open Set Complex

/-- The center error and the variation over the ball consume the two parts of the margin. -/
theorem ball_ne_zero {F : ℂ → ℂ} {s c A : ℂ} {M r err : ℝ}
    (hM : 0 ≤ M) (hball : dist s c < r)
    (hcenter : ‖F c - A‖ ≤ err) (hvar : ‖F s - F c‖ ≤ M * dist s c)
    (hmargin : M * r + err < ‖A‖) : F s ≠ 0 := by
  intro hz
  rw [hz, zero_sub, norm_neg] at hvar
  have ht : ‖A‖ ≤ ‖F c - A‖ + ‖F c‖ := by
    simpa only [dist_eq_norm, sub_zero, norm_sub_rev A (F c)] using dist_triangle A (F c) 0
  linarith [mul_le_mul_of_nonneg_left hball.le hM]

def rectangle : Set ℂ := reProdIm (Icc (3 / 4) 1) (Icc (9999999 + 1 / 4) 10000000)

theorem rectangle_convex : Convex ℝ rectangle :=
  ((convex_Icc (3 / 4 : ℝ) 1).linear_preimage Complex.reLm).inter
    ((convex_Icc (9999999 + 1 / 4 : ℝ) 10000000).linear_preimage Complex.imLm)

/-- Version consuming the derivative bound in the accepted Masullo predecessor. -/
theorem rectangle_ne_zero {F : ℂ → ℂ} {c s A : ℂ} {M r err : ℝ}
    (hc : c ∈ rectangle) (hs : s ∈ rectangle) (hM : 0 ≤ M) (hball : dist s c < r)
    (hdiff : ∀ z ∈ rectangle, DifferentiableAt ℂ F z)
    (hder : ∀ z ∈ rectangle, ‖deriv F z‖ ≤ M)
    (hcenter : ‖F c - A‖ ≤ err) (hmargin : M * r + err < ‖A‖) : F s ≠ 0 := by
  apply ball_ne_zero hM hball hcenter _ hmargin
  simpa [dist_eq_norm] using rectangle_convex.norm_image_sub_le_of_norm_deriv_le hdiff hder hc hs


end BallTrial
namespace BallTrial
open Set Complex
def center (p : ℚ × ℚ) : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩
theorem checked_character_ball {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    {p : ℚ × ℚ} {s A : ℂ} {M r e : ℝ}
    (hc : center p ∈ rectangle) (hs : s ∈ rectangle) (hM : 0 ≤ M) (hball : dist s (center p) < r)
    (hder : ∀ z ∈ rectangle, ‖deriv χ.LFunction z‖ ≤ M)
    (hencl : ‖χ.LFunction (center p) - A‖ ≤ e) (hmargin : M * r + e < ‖A‖) :
    χ.LFunction s ≠ 0 :=
  rectangle_ne_zero hc hs hM hball (fun z _ => χ.differentiableAt_LFunction z (.inr hne))
    hder hencl hmargin

end BallTrial

theorem solution {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1)
    {p : ℚ × ℚ} {s A : ℂ} {M r e : ℝ} :
    let J : Set ℂ := reProdIm (Icc (3 / 4) 1) (Icc (9999999 + 1 / 4) 10000000)
    let c : ℂ := ⟨(p.1 : ℝ), (p.2 : ℝ)⟩
    c ∈ J → s ∈ J → 0 ≤ M → dist s c < r →
      (∀ z ∈ J, ‖deriv χ.LFunction z‖ ≤ M) →
      ‖χ.LFunction c - A‖ ≤ e → M * r + e < ‖A‖ → χ.LFunction s ≠ 0 := by
  exact BallTrial.checked_character_ball χ hne (p := p) (s := s) (A := A) (M := M) (r := r) (e := e)
