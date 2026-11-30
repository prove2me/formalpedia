-- Prove2me | solution 1 for norm_sub_smul_le_of_approx
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:22:05.347116+00:00
-- url     : https://prove2.me/submissions/2b435ffa-6b02-4b40-b1cd-485cc18ff007

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_07.hex_b0.Thm_norm_isometry_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
omit [CompleteSpace E] [FiniteDimensional ℂ F]
theorem _root_.solution {ι : F →L[ℂ] E} {π : E →L[ℂ] F}
    (hadj : ∀ x y, ⟪ι x, y⟫_ℂ = ⟪x, π y⟫_ℂ) (hπι : ∀ x, π (ι x) = x)
    (V : F →L[ℂ] F) (U : E →L[ℂ] E) {ε : ℝ}
    (h : ‖ι ∘L V ∘L π + (1 - ι ∘L π) - U‖ ≤ ε) (z : ℂ) (y : F) :
    ‖(U - z • 1) (ι y)‖ ≤ ‖(V - z • 1) y‖ + ε * ‖y‖ ∧
      ‖(V - z • 1) y‖ ≤ ‖(U - z • 1) (ι y)‖ + ε * ‖y‖ := by
  set D := ι ∘L V ∘L π + (1 - ι ∘L π) - U with hD
  have hDy : ‖D (ι y)‖ ≤ ε * ‖y‖ := by
    rw [← norm_isometry_apply hadj hπι y]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hkey : ι ((V - z • 1) y) = (U - z • 1) (ι y) + D (ι y) := by
    simp only [hD, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.smul_apply, hπι, map_sub, map_smul]
    abel
  have hn : ‖(V - z • 1) y‖ = ‖(U - z • 1) (ι y) + D (ι y)‖ := by
    rw [← hkey, norm_isometry_apply hadj hπι]
  rw [hn]
  constructor
  · have := norm_sub_norm_le ((U - z • 1) (ι y)) ((U - z • 1) (ι y) + D (ι y))
    rw [sub_add_cancel_left, norm_neg] at this
    linarith
  · exact (norm_add_le _ _).trans (by linarith)
