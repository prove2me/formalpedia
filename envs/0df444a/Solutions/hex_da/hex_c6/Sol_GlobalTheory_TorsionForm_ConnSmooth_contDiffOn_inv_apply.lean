-- Prove2me | solution 1 for GlobalTheory.TorsionForm.ConnSmooth.contDiffOn_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:27.331801+00:00
-- url     : https://prove2.me/submissions/d624eea9-dd45-4623-9f68-0eb8cfa8c580

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
import Theorems.hex_02.hex_d1.Thm_GlobalTheory_TorsionForm_ConnSmooth_contDiffOn_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.ConnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.ConnSmooth
theorem _root_.solution {B : Set E} {A : E → Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun b => A b i j) B) (hd : ∀ b ∈ B, (A b).det ≠ 0) (i j : Fin g) :
    ContDiffOn ℝ ∞ (fun b => (A b)⁻¹ i j) B := by
  have e : ∀ b, (A b)⁻¹ i j = ((A b).det)⁻¹ * (A b).adjugate i j := by
    intro b; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  simp only [e]
  refine ((contDiffOn_det hA).inv hd).mul ?_
  simp only [Matrix.adjugate_apply]
  refine contDiffOn_det fun k l => ?_
  by_cases hk : k = j
  · simp only [Matrix.updateRow_apply, hk, if_true]; exact contDiffOn_const
  · simp only [Matrix.updateRow_apply, hk, if_false]; exact hA k l
end GlobalTheory.TorsionForm.ConnSmooth
