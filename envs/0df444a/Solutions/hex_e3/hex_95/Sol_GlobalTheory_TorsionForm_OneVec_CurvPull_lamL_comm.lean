-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.lamL_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:38:33.327267+00:00
-- url     : https://prove2.me/submissions/67e0b669-880f-4a53-ad3f-20d18dcacfa2

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_60.hex_47.Thm_P2M_GlobalTheory_TorsionForm_OneVec_CurvPull_wedge_neg__936038e5d82a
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
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.CurvPull
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.OneVec.CurvPull
theorem _root_.solution (S : Finset (Fin (1 + 1))) (T : Ext (1 + 1 + g) → Ext (1 + 1 + g))
    (h1 : ∀ y, wedge (dt g (0 : Fin 1)) (T y) = -T (wedge (dt g (0 : Fin 1)) y))
    (h2 : ∀ y, wedge (dtb g (0 : Fin 1)) (T y) = -T (wedge (dtb g (0 : Fin 1)) y)) (y : Ext (1 + 1 + g)) :
    lamL S (T y) = epsS S • T (lamL S y) := by
  unfold lamL epsS
  by_cases h0 : Fin.castAdd 1 (0 : Fin 1) ∈ S <;> by_cases h1' : Fin.natAdd 1 (0 : Fin 1) ∈ S <;>
    simp only [h0, h1', ite_true, ite_false, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.id_apply, wedgeL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk] <;>
    simp [h1, h2, wedge_neg']
end GlobalTheory.TorsionForm.OneVec.CurvPull
