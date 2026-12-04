-- Prove2me | solution 1 for PositivityTheory.ThKF0.RealL.ph_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:57:56.693572+00:00
-- url     : https://prove2.me/submissions/645ab6ef-2aee-496a-b9bf-dc0e8327d7c5

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
import Theorems.hex_b3.hex_52.Thm_PositivityTheory_ThKF0_RealL_ec_add
import Theorems.hex_2c.hex_5d.Thm_PositivityTheory_ThKF0_RealL_ec_zero
import Theorems.hex_6c.hex_01.Thm_PositivityTheory_ThKF0_RealL_ph_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory
open scoped Real ContDiff RealInnerProductSpace FourierTransform
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.RealL
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace PositivityTheory.ThKF0.RealL
theorem _root_.solution {q : V → ℝ} (hq : q.HasTemperateGrowth) : Function.Surjective (ph q) := fun f =>
  ⟨ph (fun x => -q x) f, by
    ext x
    rw [ph_apply hq, ph_apply hq.fun_neg, ← mul_assoc, ← ec_add, add_neg_cancel, ec_zero, one_mul]⟩
end PositivityTheory.ThKF0.RealL
