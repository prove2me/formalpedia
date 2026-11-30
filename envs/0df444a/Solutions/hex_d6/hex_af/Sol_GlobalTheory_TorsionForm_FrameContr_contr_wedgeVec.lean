-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameContr.contr_wedgeVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:37:29.262559+00:00
-- url     : https://prove2.me/submissions/4df224d7-6d97-45b7-9f72-61e0ff83955f

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Theorems.hex_2f.hex_81.Thm_GlobalTheory_TorsionForm_FrameContr_contrLin_apply
import Theorems.hex_7c.hex_c1.Thm_GlobalTheory_TorsionForm_FrameContr_contr_wedge
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_ExtFunctor_wedgeVec_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameContr
open GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.TorsionForm.FrameContr
theorem _root_.solution (k : Fin m) (v : Fin m → ℂ) (w : Ext m) :
    contr k (wedgeVec v w) = v k • w - wedgeVec v (contr k w) := by
  rw [wedgeVec_apply, wedgeVec_apply, ← contrLin_apply, map_sum]
  simp_rw [map_smul, contrLin_apply, contr_wedge, smul_sub, Finset.sum_sub_distrib, smul_smul]
  congr 1
  rw [← Finset.sum_smul]
  simp [Finset.sum_ite_eq]
end GlobalTheory.TorsionForm.FrameContr
