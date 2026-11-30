-- Prove2me | solution 1 for GlobalTheory.GradedLine.curv_lineGram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:54:32.821032+00:00
-- url     : https://prove2.me/submissions/38c738f7-302c-4a3e-bc73-23c831fd1171

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_9f.hex_a9.Thm_GlobalTheory_GradedLine_sum_eq_sum_Ioi_add
import Theorems.hex_22.hex_d4.Thm_GlobalTheory_GradedLine_sum_eq_sum_Iio_add
import Theorems.hex_56.hex_ab.Thm_GlobalTheory_GradedLine_cholB_factor
import Theorems.hex_e3.hex_bc.Thm_GlobalTheory_GradedLine_cholB_factor_tri
import Theorems.hex_aa.hex_76.Thm_GlobalTheory_GradedLine_thetaOneZero_eq
import Theorems.hex_ca.hex_19.Thm_GlobalTheory_GradedLine_curvDiag_eq
import Theorems.hex_cf.hex_af.Thm_GlobalTheory_GradedLine_curv_line_eq
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GradedLine
open GlobalTheory.CholFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ} {U : Set (ι → ℂ)}
  {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E} {π : E → ι → ℂ}
  {A e : E → Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.GradedLine
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℂ E] (ι : Type) [Fintype ι] (n : ℕ) (U : Set (ι → ℂ))
    (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (Y : Set E) (π : E → ι → ℂ)
    (A e : E → Matrix (Fin n) (Fin n) ℂ),
    IsPosFrame U H → IsFlagFamily Y U π A → IsUnitaryFlagFrame Y H π A e → ∀ y ∈ Y, ∀ i ξ η, curv (lineGram H π A i) y ξ η () () =
      curvDiag H π e i y ξ η - ∑ l ∈ Finset.Ioi i, thetaSq H π e l i y ξ η
        + ∑ l ∈ Finset.Iio i, thetaSq H π e i l y ξ η := by
  intro E _ _ _ _ _ ι _ n U H Y π A e hH hF he y hy i ξ η
  have htri : (cholB (fun x => (e x)⁻¹) y η).BlockTriangular id :=
    cholB_factor hF he hy η ▸ cholB_factor_tri hH hF he hy η
  have hθ : ∀ v, thetaOneZero H π e y v = cholC (fun x => (e x)⁻¹) y v :=
    thetaOneZero_eq hH hF he hy
  rw [curv_line_eq hH hF he hy i ξ η, curvDiag_eq hH hF he hy i ξ η, cholX, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.sub_apply, mul_apply, mul_apply]
  simp only [thetaSq, hθ]
  simp only [cholC, conjTranspose_apply, Complex.star_def, conj_conj]
  generalize cholB (fun x => (e x)⁻¹) y η = b at htri ⊢
  rw [sum_eq_sum_Ioi_add (fun l => b i l * conj (cholB (fun x => (e x)⁻¹) y ξ i l)) i
      (fun l hl => by simp only [htri hl, zero_mul]),
    sum_eq_sum_Iio_add (fun l => conj (cholB (fun x => (e x)⁻¹) y ξ l i) * b l i) i
      (fun l hl => by simp only [htri hl, mul_zero])]
  simp only [mul_comm (b _ _)]
  ring
end GlobalTheory.GradedLine
