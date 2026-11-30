-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.scC_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:40:51.440758+00:00
-- url     : https://prove2.me/submissions/69a3863e-4550-4749-a24a-d6dc31c8b5f0

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_30.hex_36.Thm_GlobalTheory_ThetaMetSmooth_im_smooth
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution (hτ : IsPeriodMap B τ) (u : ℝ) (k : Idx n g) :
    ContDiffOn ℝ ∞ (scC n τ u k) (cov B g) := by
  rcases k with ⟨i, d, r⟩ | ⟨a, r⟩ | ⟨a, c, r⟩
  · exact contDiffOn_const
  · exact contDiffOn_const
  · have hIm : ContDiffOn ℝ ∞ (fun P : Pt E g => imPart τ P.1 a c) (cov B g) := by
      have := Complex.ofRealCLM.contDiff.comp_contDiffOn (GlobalTheory.ThetaMetSmooth.im_smooth hτ a c)
      simpa [imPart, Function.comp_def] using this
    exact (contDiffOn_const.mul (contDiffOn_const.mul hIm)).neg.mul contDiffOn_const
end GlobalTheory.TorsionForm.FibreSq
