-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.eval_phaseOne_shape
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:21:46.388404+00:00
-- url     : https://prove2.me/submissions/4bd0de34-4345-4f8d-a7e3-a9618192990e

import Definitions.hex_36.hex_a9.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Shapes
import Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
import Theorems.hex_d8.hex_84.Thm_V7_Stage4AboveTwoFinalTrial_phaseOneTrace_succ
import Theorems.hex_b2.hex_64.Thm_V7_Stage4AboveTwoFinalTrial_phaseOneChecks_succ
import Theorems.hex_52.hex_d8.Thm_V7_Stage4AboveTwoFinalTrial_phaseOneState_succ
import Theorems.hex_2a.hex_89.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoObs_zero
import Theorems.hex_62.hex_9e.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoGradient_zero
import Theorems.hex_be.hex_16.Thm_V7_Stage4AboveTwoFinalTrial_eval_dual_shape
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_58.hex_ab.Thm_V7_Stage4AboveTwoFinalTrial_alpha_row
import Theorems.hex_39.hex_77.Thm_V7_Stage4AboveTwoFinalTrial_coeffB_zero
import Theorems.hex_5e.hex_23.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_zero
import Theorems.hex_b3.hex_fb.Thm_V7_Stage4AboveTwoFinalTrial_dualQ_zero
import Theorems.hex_4d.hex_61.Thm_V7_Stage4AboveTwoFinalTrial_dualR_zero
import Theorems.hex_c6.hex_70.Thm_V7_Stage4AboveTwoFinalTrial_increment_at
import Theorems.hex_11.hex_4f.Thm_V7_Stage4AboveTwoFinalTrial_increment_of_lt
import Theorems.hex_d0.hex_87.Thm_V7_Stage4AboveTwoFinalTrial_primalState_zero
import Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
import Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.alpha_row
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffB_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffC_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualQ_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualR_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.primalState_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_of_lt


attribute [local simp] V7.Stage4AboveTwoFinalTrial.phaseTwoObs_zero

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage4AboveTwoFinalTrial.semanticsPropDecidable
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k fuel : ℕ)
    (horizonEq : k + fuel = nF p eps M D)
    (hP : ∀ j < k, cocoPairHolds p M
      (phaseOneObs p eps M D x0 oracle j)
      (phaseOneObs p eps M D x0 oracle (j + 1)))
    (hlarge : eps < lpNorm (conjugateExponent p)
      (phaseOneObs p eps M D x0 oracle k).gradient) :
    ∃ m₁ m₂, FullShape p eps M D x0 oracle
      (Program.eval oracle (phaseOneBudget (nD p eps M D) fuel)
        (phaseOneProgram p eps M D (etaF p) (etaD p eps M D) x0
          (nF p eps M D) (nD p eps M D) k
          (phaseOneState p eps M D x0 oracle k)
          (phaseOneObs p eps M D x0 oracle k)
          (phaseOneChecks p eps M D x0 oracle k) fuel)
        (phaseOneNewTrace p eps M D x0 oracle k)) m₁ m₂ := by
  induction fuel generalizing k with
  | zero =>
      have hk : k = nF p eps M D := by omega
      subst k
      let G0 := normalizedGradient M D
        (phaseOneObs p eps M D x0 oracle (nF p eps M D))
      let G : VectorSeq d := fun i => if i = 0 then G0 else 0
      have hG0 : ∀ i ≤ 0, G i =
          (phaseTwoOracle p eps M D x0 oracle).gradient
            (dualQ p (etaD p eps M D) (nD p eps M D)
              (phaseTwoOracle p eps M D x0 oracle) i) := by
        intro i hi
        have hi0 : i = 0 := by omega
        subst i
        simp [G, G0, phaseTwoGradient_zero]
      have hdual := eval_dual_shape p eps M D x0 oracle 0
        (nD p eps M D) G (by omega) hP (by simp) hG0 (by simpa using hlarge)
      simpa [phaseOneProgram, phaseOneBudget, G, G0, allChecks,
        phaseTwoNewTrace, phaseTwoChecks, phaseTwoObs_zero, dualQ_zero, dualR_zero,
        phaseTwoGradient_zero, phaseTwoCenter] using hdual
  | succ fuel ih =>
      have hklt : k < nF p eps M D := by omega
      simp only [phaseOneBudget]
      rw [phaseOneProgram, Program.eval]
      have hobs : oracle.observe
          (x0 + D • (let state := phaseOneState p eps M D x0 oracle k
            let sNext := state.s - increment p (etaF p) (nF p eps M D) k •
              normalizedGradient M D (phaseOneObs p eps M D x0 oracle k)
            let vNext := aboveMirrorMap p sNext
            let xNext :=
              (weight p (etaF p) (nF p eps M D) k /
                weight p (etaF p) (nF p eps M D) (k + 1)) • state.x +
              (increment p (etaF p) (nF p eps M D) (k + 1) /
                weight p (etaF p) (nF p eps M D) (k + 1)) • vNext +
              (increment p (etaF p) (nF p eps M D) k /
                weight p (etaF p) (nF p eps M D) (k + 1)) • (vNext - state.v)
            xNext)) = phaseOneObs p eps M D x0 oracle (k + 1) := by
        change oracle.observe _ = oracle.observe
          (x0 + D • (phaseOneState p eps M D x0 oracle (k + 1)).x)
        rw [phaseOneState_succ]
      rw [hobs]
      by_cases hsmall : lpNorm (conjugateExponent p)
          (phaseOneObs p eps M D x0 oracle (k + 1)).gradient ≤ eps
      · rw [if_pos hsmall]
        refine ⟨k + 1, 0, ?_⟩
        simpa [Program.eval, phaseOneTrace_succ, phaseOneChecks_succ,
          Nat.add_sub_cancel] using
          FullShape.primalSuccess (p := p) (eps := eps) (M := M) (D := D)
            (x0 := x0) (oracle := oracle) (k + 1) (by omega) (by omega)
            hsmall (by intro j hj; exact hP j (by omega))
      · rw [if_neg hsmall]
        have hlargeNext : eps < lpNorm (conjugateExponent p)
            (phaseOneObs p eps M D x0 oracle (k + 1)).gradient := lt_of_not_ge hsmall
        by_cases hguard : cocoPairHolds p M
            (phaseOneObs p eps M D x0 oracle k)
            (phaseOneObs p eps M D x0 oracle (k + 1))
        · rw [if_pos hguard]
          have hPnext : ∀ j < k + 1, cocoPairHolds p M
              (phaseOneObs p eps M D x0 oracle j)
              (phaseOneObs p eps M D x0 oracle (j + 1)) := by
            intro j hj
            by_cases hjk : j = k
            · subst j; exact hguard
            · exact hP j (by omega)
          have hrec := ih (k + 1) (by omega) hPnext hlargeNext
          simpa [phaseOneState_succ, phaseOneTrace_succ, phaseOneChecks_succ]
            using hrec
        · rw [if_neg hguard]
          refine ⟨k + 1, 0, ?_⟩
          simpa [Program.eval, phaseOneTrace_succ, phaseOneChecks_succ,
            Nat.add_sub_cancel] using
            FullShape.primalScale (p := p) (eps := eps) (M := M) (D := D)
              (x0 := x0) (oracle := oracle) (k + 1) (by omega) (by omega)
              (by intro j hj; exact hP j (by omega)) hlargeNext hguard
end V7.Stage4AboveTwoFinalTrial
