-- Prove2me | solution 1 for FD1D.HierarchicalDynamics.finite_average_expected_hazard_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:25:38.247431+00:00
-- url     : https://prove2.me/submissions/0aa5b2d7-fc11-4f3f-a38f-14e47c7b0dbb

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
import Theorems.hex_7e.hex_31.Thm_FD1D_HierarchicalDynamics_stateHazardEnergy_nonneg
import Theorems.hex_fd.hex_30.Thm_FD1D_BellmanCertificate_DPoly_coeffs_ofNat
import Theorems.hex_90.hex_ce.Thm_FD1D_BellmanCertificate_DPoly_coeffs_one
import Theorems.hex_57.hex_82.Thm_FD1D_BellmanCertificate_DPoly_coeffs_zero
import Theorems.hex_cd.hex_d6.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_cons
import Theorems.hex_85.hex_dd.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_nil
import Theorems.hex_72.hex_38.Thm_FD1D_BellmanCertificate_DPoly_eval_const
import Theorems.hex_db.hex_57.Thm_FD1D_BellmanCertificate_DPoly_eval_zero
import Theorems.hex_d3.hex_df.Thm_FD1D_BellmanCertificate_eval1_add
import Theorems.hex_ab.hex_43.Thm_FD1D_BellmanCertificate_eval1_mul
import Theorems.hex_bc.hex_fa.Thm_FD1D_BellmanCertificate_eval1_neg
import Theorems.hex_ae.hex_e1.Thm_FD1D_BellmanCertificate_eval1_one
import Theorems.hex_ef.hex_34.Thm_FD1D_BellmanCertificate_eval1_pow
import Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
import Theorems.hex_f3.hex_29.Thm_FD1D_BellmanCertificate_eval2_add
import Theorems.hex_83.hex_f8.Thm_FD1D_BellmanCertificate_eval2_mul
import Theorems.hex_8e.hex_32.Thm_FD1D_BellmanCertificate_eval2_neg
import Theorems.hex_03.hex_3b.Thm_FD1D_BellmanCertificate_eval2_one
import Theorems.hex_83.hex_ef.Thm_FD1D_BellmanCertificate_eval2_pow
import Theorems.hex_0b.hex_88.Thm_FD1D_BellmanCertificate_eval2_zero
import Theorems.hex_7b.hex_a3.Thm_FD1D_BellmanCertificate_eval3_U
import Theorems.hex_a4.hex_e7.Thm_FD1D_BellmanCertificate_eval3_V
import Theorems.hex_ff.hex_53.Thm_FD1D_BellmanCertificate_eval3_Z
import Theorems.hex_86.hex_55.Thm_FD1D_BellmanCertificate_eval3_add
import Theorems.hex_34.hex_4a.Thm_FD1D_BellmanCertificate_eval3_fifty
import Theorems.hex_c5.hex_90.Thm_FD1D_BellmanCertificate_eval3_four
import Theorems.hex_e4.hex_ab.Thm_FD1D_BellmanCertificate_eval3_mul
import Theorems.hex_2e.hex_01.Thm_FD1D_BellmanCertificate_eval3_neg
import Theorems.hex_27.hex_74.Thm_FD1D_BellmanCertificate_eval3_one
import Theorems.hex_2b.hex_45.Thm_FD1D_BellmanCertificate_eval3_pow
import Theorems.hex_d5.hex_66.Thm_FD1D_BellmanCertificate_eval3_seven
import Theorems.hex_c7.hex_08.Thm_FD1D_BellmanCertificate_eval3_sixHundred
import Theorems.hex_d4.hex_a7.Thm_FD1D_BellmanCertificate_eval3_sub
import Theorems.hex_7e.hex_76.Thm_FD1D_BellmanCertificate_eval3_three
import Theorems.hex_1b.hex_a1.Thm_FD1D_BellmanCertificate_eval3_twelve
import Theorems.hex_16.hex_4e.Thm_FD1D_BellmanCertificate_eval3_twentyFive
import Theorems.hex_bf.hex_d6.Thm_FD1D_BellmanCertificate_eval3_two
import Theorems.hex_99.hex_fb.Thm_FD1D_BellmanCertificate_eval3_zero
import Theorems.hex_0b.hex_ea.Thm_FD1D_DeletionRule_kernel_apply
import Theorems.hex_c7.hex_c0.Thm_FD1D_FiniteKernel_expect_iterate_succ
import Theorems.hex_cd.hex_98.Thm_FD1D_FiniteLaw_expect_const
import Theorems.hex_57.hex_88.Thm_FD1D_FiniteLaw_expect_const_mul
import Theorems.hex_6d.hex_5c.Thm_FD1D_FiniteLaw_expect_mono
import Theorems.hex_02.hex_cf.Thm_FD1D_FiniteLaw_expect_nonneg
import Theorems.hex_27.hex_7f.Thm_FD1D_FiniteLaw_expect_sub
import Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
import Theorems.hex_d5.hex_40.Thm_FD1D_HierarchicalDynamics_inBlock_eq_false
import Theorems.hex_1f.hex_09.Thm_FD1D_HierarchicalDynamics_inBlock_eq_true
import Theorems.hex_91.hex_76.Thm_FD1D_HierarchicalDynamics_kernel_apply
import Theorems.hex_7c.hex_90.Thm_FD1D_HierarchicalDynamics_kernel_drift_eq_stateDrift_sub_stateRemainder
import Theorems.hex_3e.hex_1f.Thm_FD1D_HierarchicalDynamics_stateDrift_lower_bound
import Theorems.hex_2a.hex_9f.Thm_FD1D_HierarchicalDynamics_statePotential_le_log_one_add
import Theorems.hex_75.hex_38.Thm_FD1D_HierarchicalDynamics_statePotential_nonneg
import Theorems.hex_5f.hex_3f.Thm_FD1D_HierarchicalDynamics_stateRemainder_bounds
import Theorems.hex_96.hex_85.Thm_FD1D_HierarchicalPolicy_hazard_leftChild
import Theorems.hex_7e.hex_e1.Thm_FD1D_HierarchicalPolicy_hazard_rightChild
import Theorems.hex_6b.hex_05.Thm_FD1D_HierarchicalPolicy_hazard_root
import Theorems.hex_df.hex_97.Thm_FD1D_HierarchicalPolicy_intervalMass_leftChild
import Theorems.hex_a9.hex_dd.Thm_FD1D_HierarchicalPolicy_intervalMass_rightChild
import Theorems.hex_34.hex_8e.Thm_FD1D_HierarchicalPolicy_intervalMass_root
import Theorems.hex_58.hex_3b.Thm_FD1D_finite_time_hazard_drift_inequality
import Theorems.hex_5b.hex_40.Thm_FD1D_harmonicPotential_zero
import Theorems.hex_29.hex_ca.Thm_FD1D_leafCount_eq_pow
import Theorems.hex_0b.hex_18.Thm_FD1D_natFloor_parameterRatio
import Theorems.hex_87.hex_3e.Thm_FD1D_policyA_eq_parameterA
import Theorems.hex_2e.hex_ea.Thm_FD1D_transient_hazard_bound
import Theorems.hex_b5.hex_75.Thm_FD1D_weightedLevel_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_ofNat
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_one
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_nil
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_const
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_zero
attribute [local simp] FD1D.BellmanCertificate.eval1_add
attribute [local simp] FD1D.BellmanCertificate.eval1_mul
attribute [local simp] FD1D.BellmanCertificate.eval1_neg
attribute [local simp] FD1D.BellmanCertificate.eval1_one
attribute [local simp] FD1D.BellmanCertificate.eval1_pow
attribute [local simp] FD1D.BellmanCertificate.eval1_zero
attribute [local simp] FD1D.BellmanCertificate.eval2_add
attribute [local simp] FD1D.BellmanCertificate.eval2_mul
attribute [local simp] FD1D.BellmanCertificate.eval2_neg
attribute [local simp] FD1D.BellmanCertificate.eval2_one
attribute [local simp] FD1D.BellmanCertificate.eval2_pow
attribute [local simp] FD1D.BellmanCertificate.eval2_zero
attribute [local simp] FD1D.BellmanCertificate.eval3_U
attribute [local simp] FD1D.BellmanCertificate.eval3_V
attribute [local simp] FD1D.BellmanCertificate.eval3_Z
attribute [local simp] FD1D.BellmanCertificate.eval3_add
attribute [local simp] FD1D.BellmanCertificate.eval3_fifty
attribute [local simp] FD1D.BellmanCertificate.eval3_four
attribute [local simp] FD1D.BellmanCertificate.eval3_mul
attribute [local simp] FD1D.BellmanCertificate.eval3_neg
attribute [local simp] FD1D.BellmanCertificate.eval3_one
attribute [local simp] FD1D.BellmanCertificate.eval3_pow
attribute [local simp] FD1D.BellmanCertificate.eval3_seven
attribute [local simp] FD1D.BellmanCertificate.eval3_sixHundred
attribute [local simp] FD1D.BellmanCertificate.eval3_sub
attribute [local simp] FD1D.BellmanCertificate.eval3_three
attribute [local simp] FD1D.BellmanCertificate.eval3_twelve
attribute [local simp] FD1D.BellmanCertificate.eval3_twentyFive
attribute [local simp] FD1D.BellmanCertificate.eval3_two
attribute [local simp] FD1D.BellmanCertificate.eval3_zero
attribute [local simp] FD1D.DeletionRule.kernel_apply
attribute [local simp] FD1D.FiniteLaw.expect_const
attribute [local simp] FD1D.HierarchicalDynamics.deletionRule_prob
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_false
attribute [local simp] FD1D.HierarchicalDynamics.inBlock_eq_true
attribute [local simp] FD1D.HierarchicalDynamics.kernel_apply
attribute [local simp] FD1D.HierarchicalPolicy.hazard_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.hazard_root
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_leftChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_rightChild
attribute [local simp] FD1D.HierarchicalPolicy.intervalMass_root
attribute [local simp] FD1D.harmonicPotential_zero
attribute [local simp] FD1D.leafCount_eq_pow
attribute [local simp] FD1D.natFloor_parameterRatio
attribute [local simp] FD1D.policyA_eq_parameterA
attribute [local simp] FD1D.weightedLevel_zero


section
namespace FD1D
noncomputable section
open scoped BigOperators
namespace HierarchicalDynamics
variable {L m : ℕ}
private theorem expect_scaled_hazard_sub
    {α : Type*} [Fintype α] (μ : FiniteLaw α)
    (a c : ℝ) (H : α → ℝ) :
    μ.expect (fun x => a * (H x / 100 - c)) =
      a / 100 * μ.expect H - a * c := by
  calc
    μ.expect (fun x => a * (H x / 100 - c)) =
        μ.expect (fun x => a / 100 * H x - a * c) := by
          apply congrArg μ.expect
          funext x
          ring
    _ = μ.expect (fun x => a / 100 * H x) -
          μ.expect (fun _ => a * c) := μ.expect_sub _ _
    _ = a / 100 * μ.expect H - a * c := by
          rw [μ.expect_const_mul, μ.expect_const]
private theorem expect_depth_mul
    {α : Type*} [Fintype α] (μ : FiniteLaw α)
    (depth : ℝ) (H : α → ℝ) :
    μ.expect (fun x => depth * H x) = depth * μ.expect H :=
  μ.expect_const_mul depth H
end HierarchicalDynamics
end
end FD1D
end

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}
namespace FD1D.HierarchicalDynamics
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 200 * (L : ℝ) ≤ a)
    (hlogA : 200 * Real.log (1 + (m : ℝ) / a) ≤ a)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((kernel a ha hm).iterate t μ₀).expect
          (fun x => stateHazardEnergy a x L)) / (T : ℝ) ≤
      206 / (3 * (m : ℝ) ^ 2) + 1 / (T : ℝ) := by
  let K : FiniteKernel (InventoryState (DyadicNode L) m) :=
    kernel (L := L) a ha hm
  let μt : ℕ → FiniteLaw (InventoryState (DyadicNode L) m) :=
    fun t => K.iterate t μ₀
  let Phi : ℕ → ℝ := fun t => (μt t).expect (statePotential a)
  let D : ℕ → ℝ := fun t => (μt t).expect (stateDrift a)
  let R : ℕ → ℝ := fun t => (μt t).expect (stateRemainder a)
  let H : ℕ → ℝ := fun t =>
    (μt t).expect (fun x => stateHazardEnergy a x L)
  have hdrift : ∀ t < T, Phi (t + 1) - Phi t = D t - R t := by
    intro t _
    calc
      Phi (t + 1) - Phi t =
          (μt t).expect (fun x =>
            ∑ y, K x y * (statePotential a y - statePotential a x)) := by
              simpa [Phi, μt] using
                K.expect_iterate_succ μ₀ t (statePotential a)
      _ = (μt t).expect
          (fun x => stateDrift a x - stateRemainder a x) := by
            apply congrArg (μt t).expect
            funext x
            exact kernel_drift_eq_stateDrift_sub_stateRemainder a ha hm x
      _ = D t - R t := by
            rw [(μt t).expect_sub]
  have hD : ∀ t < T,
      a * (H t / 100 - 103 / (300 * (m : ℝ) ^ 2)) ≤ D t := by
    intro t _
    calc
      a * (H t / 100 - 103 / (300 * (m : ℝ) ^ 2)) =
          (μt t).expect (fun x =>
            a * (stateHazardEnergy a x L / 100 -
              103 / (300 * (m : ℝ) ^ 2))) := by
                rw [expect_scaled_hazard_sub]
                dsimp [H]
                ring
      _ ≤ D t := by
            dsimp [D]
            exact (μt t).expect_mono (stateDrift_lower_bound a ha hm)
  have hR : ∀ t < T, R t ≤ (L : ℝ) * H t := by
    intro t _
    calc
      R t ≤ (μt t).expect
          (fun x => (L : ℝ) * stateHazardEnergy a x L) := by
            dsimp [R]
            apply (μt t).expect_mono
            intro x
            exact (stateRemainder_bounds a ha hm x).2.1.trans
              (stateRemainder_bounds a ha hm x).2.2
      _ = (L : ℝ) * H t := by
            rw [expect_depth_mul]
  have hPhi0 : 0 ≤ Phi 0 := by
    dsimp [Phi]
    exact (μt 0).expect_nonneg (statePotential_nonneg a ha)
  have hPhiT : Phi T ≤ Real.log (1 + (m : ℝ) / a) := by
    calc
      Phi T ≤ (μt T).expect
          (fun _ => Real.log (1 + (m : ℝ) / a)) := by
            dsimp [Phi]
            exact (μt T).expect_mono (statePotential_le_log_one_add a ha)
      _ = Real.log (1 + (m : ℝ) / a) := (μt T).expect_const _
  have hmain :
      (a / 100 - (L : ℝ)) *
          ((∑ t ∈ Finset.range T, H t) / (T : ℝ)) ≤
        a * (103 / (300 * (m : ℝ) ^ 2)) +
          Real.log (1 + (m : ℝ) / a) / (T : ℝ) :=
    finite_time_hazard_drift_inequality Phi D R H hT hdrift hD hR
      hPhi0 hPhiT
  have hmain' :
      (a / 100 - (L : ℝ)) *
          ((∑ t ∈ Finset.range T, H t) / (T : ℝ)) ≤
        103 * a / (300 * (m : ℝ) ^ 2) +
          Real.log (1 + (m : ℝ) / a) / (T : ℝ) := by
    convert hmain using 1 <;> ring
  have hHave : 0 ≤ (∑ t ∈ Finset.range T, H t) / (T : ℝ) := by
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro t _
      exact (μt t).expect_nonneg
        (fun x => stateHazardEnergy_nonneg a x L)
    · positivity
  have hlog : 0 ≤ Real.log (1 + (m : ℝ) / a) := by
    apply Real.log_nonneg
    have : 0 ≤ (m : ℝ) / a := div_nonneg (Nat.cast_nonneg m) ha.le
    linarith
  have hbound := transient_hazard_bound
    (a := a) (L := (L : ℝ)) (m := (m : ℝ)) (T := (T : ℝ))
    (H := (∑ t ∈ Finset.range T, H t) / (T : ℝ))
    (logTerm := Real.log (1 + (m : ℝ) / a))
    ha (by exact_mod_cast hm) (by exact_mod_cast hT)
    (Nat.cast_nonneg L) hHave hlog haL hlogA hmain'
  simpa [H, μt, K] using hbound
end FD1D.HierarchicalDynamics
