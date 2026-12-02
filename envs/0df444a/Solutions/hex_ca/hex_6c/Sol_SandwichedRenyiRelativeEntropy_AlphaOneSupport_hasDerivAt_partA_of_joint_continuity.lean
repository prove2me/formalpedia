-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.hasDerivAt_partA_of_joint_continuity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:51:52.536742+00:00
-- url     : https://prove2.me/submissions/203ebf1f-43ac-4220-ae0a-82a729cdf214

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Theorems.hex_07.hex_e4.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_continuous_trace_rpow_log_of_nonneg
import Theorems.hex_86.hex_3e.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_trace_rpow_sub_eq_integral_of_nonneg
import Theorems.hex_4f.hex_db.Thm_GeneralizedPerspectiveFunction_isStrictlyPositive_of_pdSet
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct
import Theorems.hex_10.hex_de.Thm_SandwichedRenyiRelativeEntropy_tendsto_average_of_continuousAt
import Theorems.hex_ab.hex_3f.Thm_SandwichedRenyiRelativeEntropy_trace_conj_eq_trace_mul_rpow
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
section EigenvectorTransport
open QuantumState
end EigenvectorTransport
section RepresentationSupport
open QuantumState SandwichedRenyiRelativeEntropy
open scoped ComplexOrder NNReal Topology
universe uDef
variable {ℋ : Type uDef} [Qudit ℋ]
private lemma rpow_toContinuousLinearMap (A : L ℋ) (p : ℝ) :
    (CFC.rpow A p).toContinuousLinearMap = CFC.rpow A.toContinuousLinearMap p := by
  let e := QuantumChannel.linearToContinuousEndStarAlgEquiv ℋ
  letI : IsScalarTower ℝ≥0 ℂ (L ℋ) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  letI : IsScalarTower ℝ≥0 ℂ (B ℋ) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  let eNN : L ℋ ≃ₐ[ℝ≥0] B ℋ := e.toAlgEquiv.restrictScalars ℝ≥0
  change e (cfc (fun x : ℝ≥0 => x ^ p) A) = cfc (fun x : ℝ≥0 => x ^ p) (e A)
  by_cases hA : 0 ≤ A
  · have heA : (0 : B ℋ) ≤ e A := by
      exact (ContinuousLinearMap.coe_le_coe_iff
        (0 : B ℋ) A.toContinuousLinearMap).mp hA
    by_cases hf : ContinuousOn (fun x : ℝ≥0 => x ^ p) (spectrum ℝ≥0 A)
    · exact StarAlgHomClass.map_cfc (R := ℝ≥0) (S := ℂ) e _ A hf
        (StarAlgEquiv.isometry e).continuous hA heA
    · have hf' : ¬ ContinuousOn (fun x : ℝ≥0 => x ^ p)
          (spectrum ℝ≥0 (e A)) := by
        rw [show e A = eNN A from rfl, AlgEquiv.spectrum_eq eNN A]
        exact hf
      rw [cfc_apply_of_not_continuousOn A hf,
        cfc_apply_of_not_continuousOn (e A) hf', map_zero]
  · have heA : ¬ (0 : B ℋ) ≤ e A := by
      intro heA
      exact hA ((ContinuousLinearMap.coe_le_coe_iff
        (0 : B ℋ) A.toContinuousLinearMap).mpr heA)
    rw [cfc_apply_of_not_predicate A hA,
      cfc_apply_of_not_predicate (e A) heA, map_zero]
private lemma rpow_toLinearMap (A : L ℋ) (p : ℝ) :
    ((CFC.rpow A.toContinuousLinearMap p : B ℋ) : L ℋ) =
      CFC.rpow A p := by
  simpa using (congrArg ContinuousLinearMap.toLinearMap
    (rpow_toContinuousLinearMap A p)).symm
private lemma rpow_clm_toLinearMap
    (A : B ℋ) (p : ℝ) :
    ((CFC.rpow A p : B ℋ) : L ℋ) =
      CFC.rpow (A : L ℋ) p := by
  have hA : (A : L ℋ).toContinuousLinearMap = A := by
    ext x
    rfl
  simpa only [hA] using rpow_toLinearMap (A : L ℋ) p
private lemma residual_sandwichedQuasi_eq_clm_direct
    (a : ℝ) (rho sigma : B ℋ) :
    sandwichedQuasi a (rho : L ℋ) (sigma : L ℋ) =
      Tr ((CFC.rpow
        (CFC.rpow sigma ((1 - a) / (2 * a)) * rho *
          CFC.rpow sigma ((1 - a) / (2 * a))) a :
            B ℋ) : L ℋ) := by
  rw [sandwichedQuasi_eq_direct]
  change Tr (CFC.rpow
      (CFC.rpow (sigma : L ℋ) ((1 - a) / (2 * a)) * (rho : L ℋ) *
        CFC.rpow (sigma : L ℋ) ((1 - a) / (2 * a))) a) =
    Tr ((CFC.rpow
      (CFC.rpow sigma ((1 - a) / (2 * a)) * rho *
        CFC.rpow sigma ((1 - a) / (2 * a))) a : B ℋ) : L ℋ)
  rw [rpow_clm_toLinearMap]
  change _ = Tr (CFC.rpow
    (((CFC.rpow sigma ((1 - a) / (2 * a)) : B ℋ) : L ℋ) *
      (rho : L ℋ) *
      ((CFC.rpow sigma ((1 - a) / (2 * a)) : B ℋ) : L ℋ)) a)
  rw [rpow_clm_toLinearMap]
end RepresentationSupport
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
end

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : B H} (hρ : 0 ≤ ρ) (hσ : σ ∈ pdSet)
    (hjoint : ContinuousAt (fun p : ℝ × ℝ =>
      (Tr ((CFC.rpow (CFC.rpow σ ((1 - p.1) / (2 * p.1)) * ρ *
        CFC.rpow σ ((1 - p.1) / (2 * p.1))) p.2 *
        CFC.log (CFC.rpow σ ((1 - p.1) / (2 * p.1)) * ρ *
          CFC.rpow σ ((1 - p.1) / (2 * p.1))) : B H) : L H)).re) (1, 1)) :
    HasDerivAt (fun α =>
      (sandwichedQuasi α (ρ : L H) (σ : L H)).re -
        (Tr ((ρ * CFC.rpow σ ((1 - α) / α) : B H) : L H)).re)
      (Tr ((ρ * CFC.log ρ : B H) : L H)).re 1 := by
  let K : ℝ → B H := fun α => CFC.rpow σ ((1 - α) / (2 * α)) * ρ *
    CFC.rpow σ ((1 - α) / (2 * α))
  have hK (α : ℝ) : 0 ≤ K α := conjugate_nonneg_of_nonneg hρ CFC.rpow_nonneg
  let g : ℝ → ℝ → ℝ := fun α s =>
    (Tr ((CFC.rpow (K α) s * CFC.log (K α) : B H) : L H)).re
  have hK1 : K 1 = ρ := by
    change CFC.rpow σ ((1 - (1 : ℝ)) / (2 * 1)) * ρ *
      CFC.rpow σ ((1 - (1 : ℝ)) / (2 * 1)) = ρ
    rw [show ((1 : ℝ) - 1) / (2 * 1) = 0 by norm_num,
      show CFC.rpow σ 0 = 1 from CFC.rpow_zero σ
        (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet hσ).nonneg, one_mul, mul_one]
  have hg11 : g 1 1 = (Tr ((ρ * CFC.log ρ : B H) : L H)).re := by
    change (Tr ((CFC.rpow (K 1) 1 * CFC.log (K 1) : B H) : L H)).re = _
    rw [hK1, show CFC.rpow ρ 1 = ρ from CFC.rpow_one ρ hρ]
  have hint : ∀ α : ℝ, IntervalIntegrable (g α) volume 1 α := fun α =>
    (continuous_trace_rpow_log_of_nonneg (hK α)).intervalIntegrable 1 α
  have havg := tendsto_average_of_continuousAt (g := g) hjoint hint
  have hF : HasDerivAt (fun α => ∫ s in (1 : ℝ)..α, g α s) (g 1 1) 1 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have he : slope (fun α => ∫ s in (1 : ℝ)..α, g α s) 1 =
        fun α => (α - 1)⁻¹ * ∫ s in (1 : ℝ)..α, g α s := by
      funext α
      rw [slope_def_field, intervalIntegral.integral_same, sub_zero, div_eq_inv_mul]
    rw [he]
    exact havg
  rw [hg11] at hF
  apply hF.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with α hα
  rw [residual_sandwichedQuasi_eq_clm_direct, trace_conj_eq_trace_mul_rpow hσ α]
  exact trace_rpow_sub_eq_integral_of_nonneg (hK α) hα
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
