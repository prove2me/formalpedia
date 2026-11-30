-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.filter_castAdd_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:27:03.11673+00:00
-- url     : https://prove2.me/submissions/773b8aa0-41bb-4d7e-9509-098d8bc39a70

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_91.hex_b3.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_mem_join_castAdd
import Theorems.hex_47.hex_0a.Thm_GlobalTheory_TorsionForm_OneVec_StrPull_mem_join_natAdd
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
theorem _root_.solution {m g : ℕ} (k : Fin m) (S : Finset (Fin m)) (I : Finset (Fin g)) :
    (join S I).filter (· < Fin.castAdd g k) = join (S.filter (· < k)) ∅ := by
  ext x
  refine Fin.addCases (fun i => ?_) (fun c => ?_) x
  · simp only [Finset.mem_filter, mem_join_castAdd]
    exact and_congr_right fun _ => by rw [Fin.lt_def, Fin.lt_def]; simp
  · simp only [Finset.mem_filter, mem_join_natAdd]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro _ h
    simp [Fin.lt_iff_val_lt_val] at h
    omega
end GlobalTheory.TorsionForm.OneVec.CurvPull
