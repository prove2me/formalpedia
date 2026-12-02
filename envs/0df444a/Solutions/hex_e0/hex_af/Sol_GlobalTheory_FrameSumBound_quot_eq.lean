-- Prove2me | solution 1 for GlobalTheory.FrameSumBound.quot_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:11:36.540327+00:00
-- url     : https://prove2.me/submissions/8d2f1b10-1635-42b1-bf8f-7dd017a59722

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_43.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfC
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Theorems.hex_e4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_det_ne_of_orth
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FrameSumBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.FrameSumBound
theorem _root_.solution {r : ℕ} (X : Data E r) {x0 x : Frame X.Ψ r} (h0 : IsOrth X x0) (hx : IsOrth X x)
    (γ δ : GL (Fin r) E) (τ : X.Ψ) :
    ((mat x0 τ)⁻¹ * mat (lact δ x) τ) * ((mat x0 τ)⁻¹ * mat (lact γ x) τ)⁻¹ =
      (mat x0 τ)⁻¹ * ((δ * γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 * mat x0 τ := by
  have hu0 : IsUnit (mat x0 τ).det := isUnit_iff_ne_zero.mpr (ExF.det_ne_of_orth X h0 τ)
  have hu : IsUnit (mat x τ).det := isUnit_iff_ne_zero.mpr (ExF.det_ne_of_orth X hx τ)
  have e1 : ∀ γ : GL (Fin r) E,
      mat (lact γ x) τ = (γ : Matrix (Fin r) (Fin r) E).map τ.1 * mat x τ := fun _ => rfl
  have hγ : ((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 *
      (γ : Matrix (Fin r) (Fin r) E).map τ.1 = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero τ.1) (map_one τ.1)]
  have hinv : ((mat x0 τ)⁻¹ * mat (lact γ x) τ)⁻¹ =
      (mat x τ)⁻¹ * (((γ⁻¹ : GL (Fin r) E) : Matrix (Fin r) (Fin r) E).map τ.1 * mat x0 τ) := by
    apply Matrix.inv_eq_left_inv
    rw [e1]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu0, ← Matrix.mul_assoc _ _ (mat x τ), hγ,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hu]
  rw [hinv, e1, Units.val_mul, Matrix.map_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ hu]
end GlobalTheory.FrameSumBound
