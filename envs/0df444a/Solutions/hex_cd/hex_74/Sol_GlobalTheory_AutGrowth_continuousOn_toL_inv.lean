-- Prove2me | solution 1 for GlobalTheory.AutGrowth.continuousOn_toL_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T02:12:19.519479+00:00
-- url     : https://prove2.me/submissions/4aa0f683-482f-48d6-8ea0-35cc4024ddfd

import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_25.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSlowlyIncreasing
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.AutGrowth
theorem _root_.solution : ContinuousOn (fun x : Lie E a => toL (Matrix.of x)⁻¹) (invSet E a) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hd : IsUnit (Matrix.of x).det := (Matrix.isUnit_iff_isUnit_det _).1 hx
  exact continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt hd.unit)
end GlobalTheory.AutGrowth
