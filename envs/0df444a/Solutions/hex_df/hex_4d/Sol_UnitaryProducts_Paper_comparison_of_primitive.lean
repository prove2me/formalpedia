-- Prove2me | solution 1 for UnitaryProducts.Paper.comparison_of_primitive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:37:07.459531+00:00
-- url     : https://prove2.me/submissions/f1390149-4b71-49d9-a498-d063f9d77fdf

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Theorems.hex_d1.hex_ce.Thm_UnitaryProducts_Paper_comparison_with_jumps
public import Theorems.hex_f0.hex_1a.Thm_UnitaryProducts_Regulated_intervalIntegrable_on
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {a b : ℝ} (hab : a ≤ b) (K G U V Y : ℝ → 𝕄)
    (S : Set ℝ) (hS : S.Countable)
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b)
    (hYc : ContinuousOn Y (Icc a b)) (hYa : Y a = 0)
    (hYd : ∀ t ∈ Ioo a b, t ∉ S → HasDerivAt Y (K t - G t) t) :
    star (U b) * (1 - I • Y b) * V b - 1 =
      ∫ t in a..b, star (U t) * (K t * Y t - Y t * G t) * V t := by
  have hYu : ContinuousOn Y (uIcc a b) := by rwa [uIcc_of_le hab]
  have hiR := (((hKr.intervalIntegrable_on hab).mul_continuousOn hYu).sub
    ((hGr.intervalIntegrable_on hab).continuousOn_mul hYu)).smul (-I)
  have hb := comparison_with_jumps 0 (fun j ↦ if j = 0 then a else b)
    (by intro i j hij; dsimp only; split_ifs <;> first | exact le_rfl | exact hab | omega)
    (by simp) (by simp) K G U V (fun t ↦ -I • (K t * Y t - Y t * G t))
    (fun _ ↦ Y) S hS hU hV hiR
    (by intro j hj; simpa [Nat.eq_zero_of_le_zero hj] using hYc)
    (by intro j hj t ht hn; simpa using hYd t (by simpa [Nat.eq_zero_of_le_zero hj] using ht) hn)
  simp [hYa, mul_sub, sub_mul, smul_smul] at hb ⊢
  linear_combination (norm := abel) hb
end UnitaryProducts.Paper
