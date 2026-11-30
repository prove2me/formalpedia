-- Prove2me | solution 1 for O3.euclideanEstimate_potential
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:46:09.93561+00:00
-- url     : https://prove2.me/submissions/d1cd5982-d15e-4e82-8521-d961bf05e12b

import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
import Definitions.hex_e2.hex_0a.Def_O3_Stage8EuclideanRadius
import Definitions.hex_eb.hex_e9.Def_O3_Stage8EuclideanGap
import Theorems.hex_6e.hex_1b.Thm_O3_euclideanEstimate_oneStep
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanA_succ
attribute [local simp] O3.euclideanA_zero
attribute [local simp] O3.euclideanEstimateState_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ}
    (P : AdmissibleInstance d 2) {M : ℝ} (hM : 0 < M) : ∀ m,
    EuclideanEstimateAccepted P M m →
      euclideanA m * P.f (euclideanEstimateState P M m).accelerated ≤
        euclideanEstimateMinimum P M m := by
  intro m
  induction m with
  | zero =>
      intro _
      simp [euclideanEstimateMinimum, euclideanEstimateFunction,
        euclideanEstimateMinimizer,
        Stage8EuclideanMinimizer.euclideanPsiMinimizer]
  | succ k ih =>
      intro haccepted
      have hprev := ih (fun j hj => haccepted j (by omega))
      exact euclideanEstimate_oneStep P hM k hprev (haccepted k (by omega))
end O3
