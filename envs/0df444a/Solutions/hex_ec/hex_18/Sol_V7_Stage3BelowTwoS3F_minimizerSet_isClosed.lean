-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.minimizerSet_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:16:49.574049+00:00
-- url     : https://prove2.me/submissions/6dbc35be-336b-4486-acbc-69e83f4286b0

import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_bf.hex_d2.Thm_V7_Stage3BelowTwoS3F_chainChecks_length
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.chainChecks_length
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt



set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (inst : PositiveInstance p d x0) :
    IsClosed (MinimizerSet inst.oracle) := by
  have hf : Continuous inst.oracle.value := continuous_iff_continuousAt.mpr fun x =>
    (inst.coordinateGradient x).1.continuousAt
  change IsClosed {x | ∀ y, inst.oracle.value x ≤ inst.oracle.value y}
  simpa only [Set.ofPred_forall] using
    (isClosed_iInter fun y => isClosed_le hf
      (continuous_const : Continuous (fun _ : Point d => inst.oracle.value y)))
end V7.Stage3BelowTwoS3F
