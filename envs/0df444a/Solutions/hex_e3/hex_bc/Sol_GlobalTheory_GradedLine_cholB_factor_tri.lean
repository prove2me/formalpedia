-- Prove2me | solution 1 for GlobalTheory.GradedLine.cholB_factor_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:36:47.568607+00:00
-- url     : https://prove2.me/submissions/ee27bc53-968f-475a-be8a-c4e065242005

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
import Theorems.hex_da.hex_20.Thm_GlobalTheory_GradedLine_isUnit_det_frame
import Theorems.hex_21.hex_ab.Thm_GlobalTheory_GradedLine_factor_triangular
import Theorems.hex_4c.hex_62.Thm_GlobalTheory_dbar_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
    (he : IsUnitaryFlagFrame Y H π A e) {x : E} (hx : x ∈ Y) (η : E) :
    (cholB (fun x => (e x)⁻¹ * A x) x η).BlockTriangular id := by
  have hS := factor_triangular hH hF he hx
  have hu : IsUnit ((e x)⁻¹ * A x).det := by
    rw [det_mul]; exact (isUnit_nonsing_inv_det _ (isUnit_det_frame he hx)).mul (hF.isUnit x hx)
  letI := invertibleOfIsUnitDet _ hu
  refine BlockTriangular.mul (fun k i hik => ?_) (blockTriangular_inv_of_blockTriangular hS)
  rw [mdbar_apply, dbar_congr (g := fun _ => (0 : ℂ))
    (Filter.eventually_of_mem (hF.isOpen.mem_nhds hx) fun x' hx' =>
      factor_triangular hH hF he hx' hik), dbar_const]
  rfl
end GlobalTheory.GradedLine
