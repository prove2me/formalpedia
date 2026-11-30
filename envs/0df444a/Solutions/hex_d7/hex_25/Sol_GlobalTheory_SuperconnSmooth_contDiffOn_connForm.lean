-- Prove2me | solution 1 for GlobalTheory.SuperconnSmooth.contDiffOn_connForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:26:25.611146+00:00
-- url     : https://prove2.me/submissions/41495b14-d4de-4396-8910-b7ebc77d5edc

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
import Theorems.hex_d1.hex_7c.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_d01
import Theorems.hex_33.hex_9e.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_wedge
import Theorems.hex_99.hex_e5.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_contr
import Theorems.hex_28.hex_e1.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_csmul
import Theorems.hex_b6.hex_da.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_imPart
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_imPart_inv
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.SuperconnSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) (v : E) {σ : Pt E g → Ext (n + n + g)}
    (hσ : ContDiffOn ℝ ∞ σ (cov B g)) :
    ContDiffOn ℝ ∞ (fun P => connForm τ P.1 v (σ P)) (cov B g) := by
  have hm : MapsTo (Prod.fst : Pt E g → E) (cov B g) B := fun P hP => hP.1
  unfold connForm
  refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun c _ =>
    contDiffOn_csmul ?_ (contDiffOn_wedge _ (contDiffOn_contr _ hσ))
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact ContDiffOn.sum fun e _ =>
    (contDiffOn_d01 hτ.1 (contDiffOn_imPart hτ a e) contDiff_fst.contDiffOn hm contDiffOn_const).mul
      ((contDiffOn_imPart_inv hτ e c).comp contDiff_fst.contDiffOn hm)
end GlobalTheory.SuperconnSmooth
