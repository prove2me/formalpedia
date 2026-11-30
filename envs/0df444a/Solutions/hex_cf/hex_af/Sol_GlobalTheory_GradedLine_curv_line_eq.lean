-- Prove2me | solution 1 for GlobalTheory.GradedLine.curv_line_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:44:52.394889+00:00
-- url     : https://prove2.me/submissions/fdc88cde-eb4d-427b-8ab1-0abe55dbdbee

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_9f.hex_e6.Thm_GlobalTheory_CholFrame_curv_chol
import Theorems.hex_ce.hex_d6.Thm_GlobalTheory_CholFrame_gradedGram_chol
import Theorems.hex_da.hex_20.Thm_GlobalTheory_GradedLine_isUnit_det_frame
import Theorems.hex_21.hex_ab.Thm_GlobalTheory_GradedLine_factor_triangular
import Theorems.hex_c5.hex_a2.Thm_GlobalTheory_GradedLine_adaptedGram_eq
import Theorems.hex_3b.hex_d5.Thm_GlobalTheory_GradedLine_factor_diag_ne
import Theorems.hex_3e.hex_70.Thm_GlobalTheory_GradedLine_cholB_unit
import Theorems.hex_74.hex_d7.Thm_GlobalTheory_GradedLine_frame_smooth
import Theorems.hex_4e.hex_ed.Thm_GlobalTheory_GradedLine_adapted_smooth
import Theorems.hex_4c.hex_3f.Thm_GlobalTheory_GradedLine_cholB_diag
import Theorems.hex_e2.hex_9f.Thm_GlobalTheory_GradedLine_unit_conj
import Theorems.hex_e0.hex_db.Thm_GlobalTheory_GradedLine_unit_comm
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_4c.hex_62.Thm_GlobalTheory_dbar_congr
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
    curv (lineGram H π A i) y ξ η () () =
      -mdbar (fun x => cholC (fun x => (e x)⁻¹) x ξ) y η i i
        - mdel (fun x => cholB (fun x => (e x)⁻¹) x η) y ξ i i := by
  have hu := isUnit_det_frame he hy
  have hSs : MContDiffAt ∞ (fun x => (e x)⁻¹ * A x) y :=
    ((frame_smooth hF he hy).inv hu).mul (adapted_smooth hF hy)
  have hs2 : MContDiffAt 2 (fun x => (of fun _ _ => ((e x)⁻¹ * A x) i i : Matrix Unit Unit ℂ)) y :=
    fun _ _ => (hSs i i).of_le (by norm_cast)
  have hsu : IsUnit (of fun _ _ => ((e y)⁻¹ * A y) i i : Matrix Unit Unit ℂ).det := by
    rw [det_unique]; exact Ne.isUnit (factor_diag_ne hH hF he hy i)
  have hl : lineGram H π A i =ᶠ[𝓝 y] fun x =>
      (of fun _ _ => ((e x)⁻¹ * A x) i i : Matrix Unit Unit ℂ)ᵀ *
        (of fun _ _ => ((e x)⁻¹ * A x) i i : Matrix Unit Unit ℂ)ᴴᵀ :=
    Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun x hx => by
      ext ⟨⟩ ⟨⟩
      rw [lineGram, adaptedGram_eq he hx, gradedGram_chol _ (factor_triangular hH hF he hx)
        (factor_diag_ne hH hF he hx)]
      simp [mul_apply]
  have hB : (fun x => cholB (fun x => (of fun _ _ => ((e x)⁻¹ * A x) i i : Matrix Unit Unit ℂ))
      x η () ()) =ᶠ[𝓝 y] fun x => cholB (fun x => (e x)⁻¹) x η i i :=
    Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun x hx => by
      beta_reduce
      exact (cholB_unit (fun x => ((e x)⁻¹ * A x) i i) (factor_diag_ne hH hF he hx i) η).trans
        (cholB_diag hH hF he hx η i).symm
  have hC : (fun x => cholC (fun x => (of fun _ _ => ((e x)⁻¹ * A x) i i : Matrix Unit Unit ℂ))
      x ξ () ()) =ᶠ[𝓝 y] fun x => cholC (fun x => (e x)⁻¹) x ξ i i :=
    Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun x hx => by
      beta_reduce
      simp only [cholC, conjTranspose_apply]
      exact congrArg star ((cholB_unit (fun x => ((e x)⁻¹ * A x) i i)
        (factor_diag_ne hH hF he hx i) ξ).trans (cholB_diag hH hF he hx ξ i).symm)
  rw [curv_congr hl, curv_chol hs2 hsu, unit_conj hsu, cholX, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
    unit_comm (cholB _ y η), sub_self, zero_sub, mdbar_apply, mdel_apply, mdbar_apply,
    mdel_apply, dbar_congr hC, del_congr hB]
end GlobalTheory.GradedLine
