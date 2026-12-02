-- Prove2me | solution 1 for LiebAndoTrace.phiK_operatorPowerMean_eq_liebTraceMap_rpow_lm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:54:55.689223+00:00
-- url     : https://prove2.me/submissions/5aa9d1db-18e9-462e-9bde-0f9246f8a899

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_1b.hex_64.Def_Quantum_TraceInequality_LiebAndo_TraceMapLM
import Definitions.hex_c4.hex_75.Def_Quantum_TraceInequality_LiebAndo_LinearMapsDirect
import Theorems.hex_53.hex_f9.Thm_LiebAndoTrace_phiK_operatorPowerMean_eq_liebTraceMap_lm
import Theorems.hex_b3.hex_f8.Thm_CFCTransport_cfc_rpow_toCLM
import Theorems.hex_c9.hex_05.Thm_HilbertSchmidtOperatorSpace_rightMulHS_cfcR
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_21.hex_10.Thm_LiebAndoTrace_pdSet_rpow_of_mem_Icc_zero_one_transport
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean Module.End Polynomial
namespace LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
private lemma toCLM_rpow (A : L ℋ) (p : ℝ) :
    (A ^ p).toContinuousLinearMap = A.toContinuousLinearMap ^ p := by
  simpa only [CFC.rpow_eq_pow] using CFCTransport.cfc_rpow_toCLM A p
variable [Nontrivial ℋ]
private lemma pdSetLM_rpow {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {B : L ℋ} (hB : B ∈ SandwichedRenyiRelativeEntropy.pdSetLM (ℋ := ℋ)) :
    B ^ β ∈ SandwichedRenyiRelativeEntropy.pdSetLM (ℋ := ℋ) := by
  change (B ^ β).toContinuousLinearMap ∈ pdSet (ℋ := ℋ)
  rw [toCLM_rpow]
  exact pdSet_rpow_of_mem_Icc_zero_one_transport hβ hB
private lemma rightMulHS_power_comp_lm {β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (B : L ℋ)
    (hB : B ∈ SandwichedRenyiRelativeEntropy.pdSetLM (ℋ := ℋ)) :
    cfcR (ℋ := HSOp ℋ) (fun x : ℝ ↦ (x ^ β) ^ t)
        (rightMulHS B.toContinuousLinearMap) =
      cfcR (ℋ := HSOp ℋ) (fun x : ℝ ↦ x ^ t)
        (rightMulHS (B ^ β).toContinuousLinearMap) := by
  let C := B.toContinuousLinearMap
  have hC : C ∈ pdSet (ℋ := ℋ) := hB
  have hC0 : 0 ≤ C :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) C (ha := hC.1)).2
      fun _ hx => (hC.2 hx).le
  have hf : ContinuousOn (fun x : ℝ ↦ x ^ β) (spectrum ℝ C) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x β
      (Or.inl (ne_of_gt (hC.2 hx)))).continuousWithinAt
  have hg : ContinuousOn (fun x : ℝ ↦ x ^ t)
      ((fun x : ℝ ↦ x ^ β) '' spectrum ℝ C) := by
    rintro x ⟨y, hy, rfl⟩
    exact (Real.continuousAt_rpow_const (y ^ β) t
      (Or.inl (ne_of_gt (Real.rpow_pos_of_pos (hC.2 hy) β)))).continuousWithinAt
  have hcomp : cfcR (fun x : ℝ ↦ (x ^ β) ^ t) C =
      cfcR (fun x : ℝ ↦ x ^ t) (C ^ β) := by
    rw [CFC.rpow_eq_cfc_real (a := C) (y := β) (ha := hC0)]
    exact cfc_comp (fun x : ℝ ↦ x ^ t) (fun x : ℝ ↦ x ^ β) C hC.1 hg hf
  have hpow := pdSet_rpow_of_mem_Icc_zero_one_transport hβ hC
  have hpcont : ContinuousOn (fun x : ℝ ↦ x ^ t) (spectrum ℝ (C ^ β)) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x t
      (Or.inl (ne_of_gt (hpow.2 hx)))).continuousWithinAt
  rw [toCLM_rpow]
  change cfcR (ℋ := HSOp ℋ) (fun x : ℝ ↦ (x ^ β) ^ t) (rightMulHS C) =
    cfcR (ℋ := HSOp ℋ) (fun x : ℝ ↦ x ^ t) (rightMulHS (C ^ β))
  rw [← rightMulHS_cfcR (fun x : ℝ ↦ (x ^ β) ^ t) C hC.1
    (hg.comp hf (Set.mapsTo_image _ _)),
    hcomp, rightMulHS_cfcR _ (C ^ β) hpow.1 hpcont]
end LiebAndoTrace
end

set_option autoImplicit true
open QuantumState LownerHeinzTheorem GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace OperatorGeometricMean Module.End Polynomial
open LiebAndoTrace
universe u
variable {ℋ : Type u} [Qudit ℋ]
attribute [local instance] LiebAndoTrace.linearTraceNonnegSpectrumClass
variable [Nontrivial ℋ]
namespace LiebAndoTrace
theorem _root_.solution {q β : ℝ}
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (K A B : L ℋ)
    (hA : A ∈ SandwichedRenyiRelativeEntropy.pdSetLM (ℋ := ℋ))
    (hB : B ∈ SandwichedRenyiRelativeEntropy.pdSetLM (ℋ := ℋ)) :
    phiK K.toContinuousLinearMap
      (operatorPowerMean (ℋ := HSOp ℋ) q β
        (leftMulHS A.toContinuousLinearMap) (rightMulHS B.toContinuousLinearMap)) =
      liebTraceMap q K A (B ^ β) := by
  have hmean : operatorPowerMean (ℋ := HSOp ℋ) q β
      (leftMulHS A.toContinuousLinearMap) (rightMulHS B.toContinuousLinearMap) =
      operatorPowerMean (ℋ := HSOp ℋ) q 1
        (leftMulHS A.toContinuousLinearMap) (rightMulHS (B ^ β).toContinuousLinearMap) := by
    unfold operatorPowerMean generalizedPerspective hSqrt hInvSqrt
    simp only [Real.rpow_one]
    rw [rightMulHS_power_comp_lm hβ ((1 : ℝ) / 2) B hB,
      rightMulHS_power_comp_lm hβ ((-1 : ℝ) / 2) B hB]
  rw [hmean]
  exact phiK_operatorPowerMean_eq_liebTraceMap_lm K A (B ^ β) hA (pdSetLM_rpow hβ hB)
end LiebAndoTrace
