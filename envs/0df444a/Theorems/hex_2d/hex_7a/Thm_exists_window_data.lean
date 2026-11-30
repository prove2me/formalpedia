-- Prove2me | Theorems.hex_2d.hex_7a.Thm_exists_window_data
-- name    : exists_window_data
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:13.032425+00:00
-- url     : https://prove2.me/theorems/2d7af0ae-c52a-53c8-a51d-e712f097ec8a
-- title:
--   exists window data: exists window data
-- statement:
--   Local data around a crossing time.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7176-L7261
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7176-L7261

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem exists_window_data {b : ℝ} {U : ℝ → E →L[ℂ] E} (hU : IsAdmissiblePath b U) {α : ℝ}
    (heα : exp (α * I) ≠ 1) {t h₀ : ℝ} (hh₀ : 0 < h₀) (hwin : Icc (t - h₀) (t + h₀) ⊆ Ioo 0 b)
    (hfin : {t ∈ Ioo 0 b | ∃ x : E, x ≠ 0 ∧ U t x = exp (α * I) • x}.Finite)
    [FiniteDimensional ℂ (LinearMap.ker
      ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E))] :
    ∃ r > 0, r ≤ h₀ ∧ ∃ δ > 0, δ ≤ Real.pi ∧ ∃ c > 0, ∃ g > 0,
      (∀ u ∈ Icc (t - r) (t + r), ∀ x, c * ‖x‖ ≤ ‖(U u - exp ((α + δ : ℝ) * I) • 1) x‖) ∧
      (∀ x, U (t - r) x = exp (α * I) • x → x = 0) ∧
      (∀ x, U (t + r) x = exp (α * I) • x → x = 0) ∧
      (∀ x ∈ (LinearMap.ker
          ((U t - exp (α * I) • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E))ᗮ,
        g * ‖x‖ ≤ ‖(U t - exp (α * I) • 1) x‖) ∧
      ‖exp (δ * I) - 1‖ ≤ g / 8 ∧ ‖U (t + r) - U t‖ ≤ g / 4 := by sorry
