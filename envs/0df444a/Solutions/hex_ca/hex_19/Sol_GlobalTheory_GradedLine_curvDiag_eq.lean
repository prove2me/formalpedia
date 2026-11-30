-- Prove2me | solution 1 for GlobalTheory.GradedLine.curvDiag_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:38:03.824107+00:00
-- url     : https://prove2.me/submissions/1860ea3b-cf66-4003-885a-418a231714da

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_9f.hex_e6.Thm_GlobalTheory_CholFrame_curv_chol
import Theorems.hex_73.hex_97.Thm_GlobalTheory_GradedLine_gram_frame
import Theorems.hex_da.hex_20.Thm_GlobalTheory_GradedLine_isUnit_det_frame
import Theorems.hex_74.hex_d7.Thm_GlobalTheory_GradedLine_frame_smooth
import Theorems.hex_f6.hex_df.Thm_GlobalTheory_GradedLine_gram_eventually
import Theorems.hex_c6.hex_56.Thm_GlobalTheory_HermFrame_IsHermFrame_mContDiffAt
import Theorems.hex_57.hex_eb.Thm_GlobalTheory_HermFrame_curv_comp_holo
import Theorems.hex_66.hex_92.Thm_GlobalTheory_HermFrame_form_mulVec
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
theorem _root_.solution (hH : IsPosFrame U H) (hF : IsFlagFamily Y U π A)
    (he : IsUnitaryFlagFrame Y H π A e) {y : E} (hy : y ∈ Y) (i : Fin n) (ξ η : E) :
    curvDiag H π e i y ξ η = cholX (fun x => (e x)⁻¹) y ξ η i i := by
  have hu := isUnit_det_frame he hy
  have hK := hH.isHermFrame.mContDiffAt (hF.mapsTo hy)
  have hπ : ContDiffAt ℂ ∞ π y := hF.hol_proj.contDiffAt (hF.isOpen.mem_nhds hy)
  have he' := frame_smooth hF he hy
  have hP : MContDiffAt 2 (fun x => (e x)⁻¹) y := (he'.of_le (by norm_cast)).inv hu
  rw [curvDiag, ← curv_comp_holo (hK.of_le (by norm_cast))
      (hH.isHermFrame.isUnit _ (hF.mapsTo hy)) (hπ.of_le (by norm_cast)),
    curv_congr (gram_eventually hF he hy), curv_chol hP (isUnit_nonsing_inv_det _ hu)]
  rw [nonsing_inv_nonsing_inv _ hu]
  have hc : (fun a => e y a i) = e y *ᵥ Pi.single i 1 := by
    ext a; simp [mulVec, dotProduct, Pi.single_apply]
  rw [hc, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hu,
    Matrix.mul_one, ← mulVec_mulVec, form_mulVec, gram_frame he hy, one_mulVec]
  simp [mulVec, dotProduct, Pi.single_apply]
end GlobalTheory.GradedLine
