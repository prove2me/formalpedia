-- Prove2me | solution 1 for GlobalTheory.SuperconnDiff.wedge_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:10:56.57248+00:00
-- url     : https://prove2.me/submissions/8de96d95-3bda-4217-a5bb-6871a6190581

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SuperconnDiff
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
namespace GlobalTheory.SuperconnDiff
theorem _root_.solution {N : ℕ} (i : Fin N) {F : Y → Ext N} {y : Y} (hF : DifferentiableAt ℝ F y) :
    DifferentiableAt ℝ (fun q => wedge i (F q)) y := by
  rw [differentiableAt_pi]
  intro S
  simp only [wedge]
  split_ifs
  · exact ((differentiableAt_pi.1 hF) _).const_mul _
  · exact differentiableAt_const _
end GlobalTheory.SuperconnDiff
