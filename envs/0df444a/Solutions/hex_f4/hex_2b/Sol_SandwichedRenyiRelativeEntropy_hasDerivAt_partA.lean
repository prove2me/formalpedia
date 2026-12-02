-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.hasDerivAt_partA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:46:14.334957+00:00
-- url     : https://prove2.me/submissions/b3aaace0-6aff-4044-8f80-15e1393c7719

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Theorems.hex_ab.hex_3f.Thm_SandwichedRenyiRelativeEntropy_trace_conj_eq_trace_mul_rpow
import Theorems.hex_10.hex_de.Thm_SandwichedRenyiRelativeEntropy_tendsto_average_of_continuousAt
import Theorems.hex_2c.hex_8e.Thm_SandwichedRenyiRelativeEntropy_trace_rpow_sub_eq_integral
import Theorems.hex_8c.hex_26.Thm_SandwichedRenyiRelativeEntropy_continuousAt_quasiIntegrand
import Theorems.hex_c3.hex_59.Thm_CFC_continuous_rpow_exponent
import Theorems.hex_4f.hex_db.Thm_GeneralizedPerspectiveFunction_isStrictlyPositive_of_pdSet
import Theorems.hex_3f.hex_30.Thm_GeneralizedPerspectiveFunction_pdSet_membership_certificate
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_18.hex_2e.Thm_QuantumState_continuous_re_trace
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct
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
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
section Umegaki
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ] in
private lemma alphaOne_toCLM_toLinearMap (f : B ℋ) :
    (f : L ℋ).toContinuousLinearMap = f := by
  ext x
  rfl
omit [Nontrivial ℋ] in
private lemma alphaOne_rpow_toContinuousLinearMap (A : L ℋ) (p : ℝ) :
    (CFC.rpow A p).toContinuousLinearMap = CFC.rpow A.toContinuousLinearMap p := by
  let e : L ℋ ≃⋆ₐ[ℂ] B ℋ :=
    { LinearMap.toContinuousLinearMap with
      map_mul' := fun _ _ => rfl
      map_star' := fun A => by
        rw [LinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint]
        exact LinearMap.adjoint_toContinuousLinearMap A }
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
omit [Nontrivial ℋ] in
private lemma alphaOne_rpow_toLinearMap (A : B ℋ) (p : ℝ) :
    ((CFC.rpow A p : B ℋ) : L ℋ) =
      CFC.rpow (A : L ℋ) p := by
  have h := alphaOne_rpow_toContinuousLinearMap (A : L ℋ) p
  rw [alphaOne_toCLM_toLinearMap] at h
  simpa using (congrArg ContinuousLinearMap.toLinearMap h).symm
omit [Nontrivial ℋ] in
private lemma alphaOne_sandwichedQuasi_eq_clm_direct
    (a : ℝ) (rho sigma : B ℋ) :
    sandwichedQuasi a (rho : L ℋ) (sigma : L ℋ) =
      Tr ((CFC.rpow
        (CFC.rpow sigma ((1 - a) / (2 * a)) * rho *
          CFC.rpow sigma ((1 - a) / (2 * a))) a : B ℋ) : L ℋ) := by
  rw [sandwichedQuasi_eq_direct]
  change Tr (CFC.rpow
      (CFC.rpow (sigma : L ℋ) ((1 - a) / (2 * a)) * (rho : L ℋ) *
        CFC.rpow (sigma : L ℋ) ((1 - a) / (2 * a))) a) =
    Tr ((CFC.rpow
      (CFC.rpow sigma ((1 - a) / (2 * a)) * rho *
        CFC.rpow sigma ((1 - a) / (2 * a))) a : B ℋ) : L ℋ)
  rw [alphaOne_rpow_toLinearMap]
  change _ = Tr (CFC.rpow
    (((CFC.rpow sigma ((1 - a) / (2 * a)) : B ℋ) : L ℋ) * (rho : L ℋ) *
      ((CFC.rpow sigma ((1 - a) / (2 * a)) : B ℋ) : L ℋ)) a)
  rw [alphaOne_rpow_toLinearMap]
omit [Nontrivial ℋ] in
private lemma alphaOne_trace_sub (A B : ℋ →L[ℂ] ℋ) :
    Tr ((A - B : ℋ →L[ℂ] ℋ) : L ℋ) =
      Tr (A : L ℋ) - Tr (B : L ℋ) := by
  change traceCLM (A - B) = traceCLM A - traceCLM B
  exact map_sub traceCLM A B
end Umegaki
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : B ℋ}
    (hρ : ρ ∈ pdSet (ℋ := ℋ)) (hσ : σ ∈ pdSet (ℋ := ℋ)) :
    HasDerivAt (fun α =>
        (sandwichedQuasi α (ρ : L ℋ) (σ : L ℋ)).re -
        (Tr ((ρ * CFC.rpow σ ((1 - α) / α) : B ℋ) : L ℋ)).re)
      ((Tr ((ρ * CFC.log ρ : B ℋ) : L ℋ)).re) 1 := by
  set K : ℝ → B ℋ := fun α =>
    CFC.rpow σ ((1 - α) / (2 * α)) * ρ * CFC.rpow σ ((1 - α) / (2 * α)) with hKdef
  have hKpd : ∀ α, K α ∈ pdSet (ℋ := ℋ) := by
    intro α
    rw [hKdef]
    have hPsp : IsStrictlyPositive (CFC.rpow σ ((1 - α) / (2 * α))) := by
      rw [CFC.rpow_eq_pow]
      exact IsStrictlyPositive.rpow σ ((1 - α) / (2 * α))
        (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet hσ)
    apply (pdSet_membership_certificate _).2
    change IsStrictlyPositive (CFC.rpow σ ((1 - α) / (2 * α)) * ρ *
      CFC.rpow σ ((1 - α) / (2 * α)))
    exact ⟨conjugate_nonneg_of_nonneg (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet
      hρ).nonneg
        CFC.rpow_nonneg,
      ((hPsp.isUnit.mul (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet
        hρ).isUnit).mul hPsp.isUnit)⟩
  have hKsp : ∀ α, IsStrictlyPositive (K α) := fun α =>
    GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet (hKpd α)
  set g : ℝ → ℝ → ℝ := fun α s =>
    (Tr ((CFC.rpow (K α) s * CFC.log (K α) : B ℋ) : L ℋ)).re with hgdef
  have hK1 : K 1 = ρ := by
    have hP1 : CFC.rpow σ ((1 - (1:ℝ)) / (2 * 1)) = 1 := by
      rw [show ((1 - (1:ℝ)) / (2 * 1)) = 0 by norm_num]
      exact CFC.rpow_zero σ (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet hσ).nonneg
    rw [hKdef]
    change CFC.rpow σ ((1 - (1:ℝ)) / (2 * 1)) * ρ * CFC.rpow σ ((1 - (1:ℝ)) / (2 * 1)) = ρ
    rw [hP1, one_mul, mul_one]
  have hg11 : g 1 1 =
      (Tr ((ρ * CFC.log ρ : B ℋ) : L ℋ)).re := by
    simp only [hgdef, hK1]
    rw [show CFC.rpow ρ 1 = ρ from CFC.rpow_one ρ
      (GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet hρ).nonneg]
  -- joint continuity of g at (1,1)
  have hjoint : ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (1, 1) := by
    have := continuousAt_quasiIntegrand hρ hσ
    rwa [hgdef]
  -- integrability of g α
  have hint : ∀ α : ℝ, IntervalIntegrable (g α) volume 1 α := by
    intro α
    apply Continuous.intervalIntegrable
    rw [hgdef]
    exact QuantumState.continuous_re_trace.comp
      ((CFC.continuous_rpow_exponent (hKsp α)).mul continuous_const)
  -- averaging: the difference quotient tends to g 1 1
  have havg := tendsto_average_of_continuousAt hjoint hint
  -- HasDerivAt of the integral form
  have hF : HasDerivAt (fun α => ∫ s in (1:ℝ)..α, g α s) (g 1 1) 1 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : slope (fun α => ∫ s in (1:ℝ)..α, g α s) 1
        = fun α => (α - 1)⁻¹ * ∫ s in (1:ℝ)..α, g α s := by
      funext α
      rw [slope_def_field, intervalIntegral.integral_same, sub_zero, div_eq_inv_mul]
    rw [hslope]; exact havg
  -- the Part A function equals the integral form
  have hfunc : (fun α =>
      (sandwichedQuasi α (ρ : L ℋ) (σ : L ℋ)).re -
      (Tr ((ρ * CFC.rpow σ ((1 - α) / α) : B ℋ) : L ℋ)).re)
      = (fun α => ∫ s in (1:ℝ)..α, g α s) := by
    funext α
    have hsq : (sandwichedQuasi α (ρ : L ℋ) (σ : L ℋ)).re =
        (Tr ((CFC.rpow (K α) α : B ℋ) : L ℋ)).re := by
      rw [alphaOne_sandwichedQuasi_eq_clm_direct]
    have hcyc : (Tr ((ρ * CFC.rpow σ ((1 - α) / α) : B ℋ) : L ℋ)).re =
        (Tr ((CFC.rpow (K α) 1 : B ℋ) : L ℋ)).re := by
      rw [trace_conj_eq_trace_mul_rpow hσ α,
        show CFC.rpow (K α) 1 = K α from CFC.rpow_one (K α) (hKsp α).nonneg, hKdef]
    rw [hsq, hcyc, ← Complex.sub_re]
    have htrace := trace_rpow_sub_eq_integral (hKsp α) α
    rw [show Tr ((CFC.rpow (K α) α : B ℋ) : L ℋ) -
        Tr ((CFC.rpow (K α) 1 : B ℋ) : L ℋ) =
        Tr ((CFC.rpow (K α) α - CFC.rpow (K α) 1 : B ℋ) : L ℋ) by
          exact (alphaOne_trace_sub _ _).symm,
      htrace, hgdef]
  rw [hfunc, ← hg11]
  exact hF
end SandwichedRenyiRelativeEntropy
