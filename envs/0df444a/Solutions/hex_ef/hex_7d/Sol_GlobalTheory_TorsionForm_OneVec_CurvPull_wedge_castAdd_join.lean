-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.wedge_castAdd_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:37:18.582063+00:00
-- url     : https://prove2.me/submissions/5497e7a9-d2a5-4244-ab60-a40015c3bee9

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_f9.hex_f3.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_filter_castAdd_join
import Theorems.hex_1a.hex_75.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_card_join
import Theorems.hex_20.hex_22.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_erase_castAdd_join
import Theorems.hex_91.hex_b3.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_mem_join_castAdd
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
open GlobalTheory.TorsionForm.OneVec.StrPull
namespace GlobalTheory.TorsionForm.OneVec.CurvPull
theorem _root_.solution {m g : ℕ} (k : Fin m) (x : Ext (m + g)) (S : Finset (Fin m))
    (I : Finset (Fin g)) : wedge (Fin.castAdd g k) x (join S I) = wedge k (fun S' => x (join S' I)) S := by
  have hs : sgn (Fin.castAdd g k) (join S I) = sgn k S := by
    unfold sgn; rw [filter_castAdd_join, card_join]; simp
  simp only [wedge, mem_join_castAdd, hs, erase_castAdd_join]
end GlobalTheory.TorsionForm.OneVec.CurvPull
