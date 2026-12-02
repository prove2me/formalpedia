-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatSame.isFactor_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:15:48.31617+00:00
-- url     : https://prove2.me/submissions/dbfb1322-bf60-437b-9a08-9ad6e0aad681

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Definitions.hex_84.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumUniquenessOnSimplyConnected
import Theorems.hex_90.hex_93.Thm_GlobalTheory_FlatRigidity_differentiableOn_transl
import Theorems.hex_4d.hex_8e.Thm_GlobalTheory_FlatRigidity_transl_mem
import Theorems.hex_7e.hex_4e.Thm_GlobalTheory_FlatRigidity_transl_transl
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_PrimLift_Etale_proj_mk
import Theorems.hex_04.hex_47.Thm_GlobalTheory_PrimLift_Etale_val_mk
import Theorems.hex_14.hex_41.Thm_GlobalTheory_TranslFlat_differentiableOn_transl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrimLift.Etale.proj_mk
attribute [local simp] GlobalTheory.PrimLift.Etale.val_mk



set_option autoImplicit false
open Set Matrix GlobalTheory.TorsionForm GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatSame
namespace GlobalTheory.TorsionForm.FlatSame
theorem _root_.solution {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) {M : Submodule ℤ (Fl g)}
    {j : Fl g → Pt E g → ℂ} (hj : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsFactor B τ M j) (x : Fl g) :
    GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.IsFactor B τ M (translPullFactor τ x j) := by
  refine ⟨fun l hl => ⟨?_, fun P hP => (hj.1 l hl).2 _ (GlobalTheory.FlatRigidity.transl_mem τ x hP)⟩,
    fun l hl l' hl' P hP => ?_⟩
  · exact (hj.1 l hl).1.comp (GlobalTheory.FlatRigidity.differentiableOn_transl hτ x)
      fun P hP => GlobalTheory.FlatRigidity.transl_mem τ x hP
  · have hc : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.transl τ x (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.transl τ l' P) =
        GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.transl τ l' (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.transl τ x P) := by
      rw [GlobalTheory.FlatRigidity.transl_transl, GlobalTheory.FlatRigidity.transl_transl, add_comm]
    simp only [translPullFactor]
    rw [hc]
    exact hj.2 l hl l' hl' _ (GlobalTheory.FlatRigidity.transl_mem τ x hP)
end GlobalTheory.TorsionForm.FlatSame
