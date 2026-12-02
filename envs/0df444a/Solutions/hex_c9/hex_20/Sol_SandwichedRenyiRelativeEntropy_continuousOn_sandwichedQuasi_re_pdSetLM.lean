-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.continuousOn_sandwichedQuasi_re_pdSetLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:31:05.019661+00:00
-- url     : https://prove2.me/submissions/515901d0-8668-441c-96a1-6ac7105718ba

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Definitions.hex_7e.hex_7a.Def_Quantum_QuantumEntropy_SandwichedRenyi_PositiveDefiniteLinear
import Theorems.hex_3f.hex_30.Thm_GeneralizedPerspectiveFunction_pdSet_membership_certificate
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
open QuantumState
open scoped ComplexOrder NNReal Topology
namespace SandwichedRenyiRelativeEntropy
section RepresentationSupport
universe uRep
variable {ℋ : Type uRep} [Qudit ℋ]
private lemma continuity_toCLM_toLinearMap
    {ℋ : Type uRep} [Qudit ℋ] (f : B ℋ) :
    (f : L ℋ).toContinuousLinearMap = f := by
  ext x
  rfl
private lemma continuity_rpow_toContinuousLinearMap
    {ℋ : Type uRep} [Qudit ℋ] (A : L ℋ) (p : ℝ) :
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
private lemma continuity_rpow_toLinearMap
    {ℋ : Type uRep} [Qudit ℋ] (A : B ℋ) (p : ℝ) :
    ((CFC.rpow A p : B ℋ) : L ℋ) =
      CFC.rpow (A : L ℋ) p := by
  have h := continuity_rpow_toContinuousLinearMap (A : L ℋ) p
  rw [continuity_toCLM_toLinearMap] at h
  simpa using (congrArg ContinuousLinearMap.toLinearMap h).symm
private lemma continuity_sandwichedQuasi_eq_clm_direct
    {ℋ : Type uRep} [Qudit ℋ] (a : ℝ) (rho sigma : B ℋ) :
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
  rw [continuity_rpow_toLinearMap]
  change _ = Tr (CFC.rpow
    (((CFC.rpow sigma ((1 - a) / (2 * a)) : B ℋ) : L ℋ) * (rho : L ℋ) *
      ((CFC.rpow sigma ((1 - a) / (2 * a)) : B ℋ) : L ℋ)) a)
  rw [continuity_rpow_toLinearMap]
end RepresentationSupport
section Monotonicity
open MeasureTheory QuantumChannel TensorProduct GeneralizedPerspectiveFunction
universe u₅
variable {ℋ : Type u₅} [Qudit ℋ] [Nontrivial ℋ]
private lemma pdSetLM_spectrum_nnreal_subset_Ioi
    {ℋ_aux : Type u₅} [Qudit ℋ_aux] [Nontrivial ℋ_aux]
    {A : B ℋ_aux} (hA : A ∈ pdSet (ℋ := ℋ_aux)) :
    spectrum ℝ≥0 A ⊆ Set.Ioi 0 := by
  intro r hr
  have hA_unit : IsUnit A := ((pdSet_membership_certificate A).1 hA).isUnit
  have h0_notMem : (0 : ℝ≥0) ∉ spectrum ℝ≥0 A :=
    (spectrum.zero_notMem_iff (R := ℝ≥0)).mpr hA_unit
  rcases lt_or_eq_of_le (show (0 : ℝ≥0) ≤ r by positivity) with hr_pos | hr_zero
  · exact hr_pos
  · rw [← hr_zero] at hr
    exact (h0_notMem hr).elim
private lemma rpow_continuousOn_pdSetLM
    {ℋ_aux : Type u₅} [Qudit ℋ_aux] [Nontrivial ℋ_aux] (p : ℝ) :
    ContinuousOn (fun A : B ℋ_aux => CFC.rpow A p)
      (pdSet (ℋ := ℋ_aux)) := by
  -- Strict positivity excludes zero from every spectrum, including for negative exponents.
  have h_subset :
      (⋃ A ∈ pdSet (ℋ := ℋ_aux), spectrum ℝ≥0 A) ⊆ Set.Ioi 0 := by
    intro r hr
    rw [Set.mem_iUnion₂] at hr
    obtain ⟨A, hA, hrA⟩ := hr
    exact pdSetLM_spectrum_nnreal_subset_Ioi hA hrA
  have h_nhds :
      (Set.Ioi 0 : Set ℝ≥0) ∈
        𝓝ˢ (⋃ A ∈ pdSet (ℋ := ℋ_aux), spectrum ℝ≥0 A) :=
    isOpen_Ioi.mem_nhdsSet.mpr h_subset
  have h_nn : ∀ A ∈ pdSet (ℋ := ℋ_aux), (0 : B ℋ_aux) ≤ A :=
    fun A hA => ((pdSet_membership_certificate A).1 hA).nonneg
  have h_f_cont : ContinuousOn (fun x : ℝ≥0 => x ^ p) (Set.Ioi 0) :=
    NNReal.continuousOn_rpow_const (.inl (by simp : (0 : ℝ≥0) ∉ Set.Ioi 0))
  exact (continuousOn_id (s := pdSet (ℋ := ℋ_aux))).cfc_nnreal_of_mem_nhdsSet
    (s := Set.Ioi 0) (f := (· ^ p)) h_nhds (ha' := h_nn) (hf := h_f_cont)
private lemma rpow_conj_continuousOn_pdSetLM
    {ℋ_aux : Type u₅} [Qudit ℋ_aux] [Nontrivial ℋ_aux] (β : ℝ) :
    ContinuousOn
      (fun p : B ℋ_aux × B ℋ_aux =>
        CFC.rpow p.2 β * p.1 * CFC.rpow p.2 β)
      (pdSet (ℋ := ℋ_aux) ×ˢ pdSet (ℋ := ℋ_aux)) := by
  have h_rpow_snd : ContinuousOn
      (fun p : B ℋ_aux × B ℋ_aux => CFC.rpow p.2 β)
      (pdSet (ℋ := ℋ_aux) ×ˢ pdSet (ℋ := ℋ_aux)) :=
    (rpow_continuousOn_pdSetLM (ℋ_aux := ℋ_aux) β).comp continuousOn_snd
      (fun _ hx => (Set.mem_prod.mp hx).2)
  have h_fst : ContinuousOn
      (fun p : B ℋ_aux × B ℋ_aux => p.1)
      (pdSet (ℋ := ℋ_aux) ×ˢ pdSet (ℋ := ℋ_aux)) := continuousOn_fst
  exact (h_rpow_snd.mul h_fst).mul h_rpow_snd
private lemma rpow_conj_mem_pdSetLM
    {ℋ_aux : Type u₅} [Qudit ℋ_aux] [Nontrivial ℋ_aux] (β : ℝ)
    {ρ σ : B ℋ_aux}
    (hρ : ρ ∈ pdSet (ℋ := ℋ_aux)) (hσ : σ ∈ pdSet (ℋ := ℋ_aux)) :
    (CFC.rpow σ β * ρ * CFC.rpow σ β) ∈ pdSet (ℋ := ℋ_aux) := by
  have hP_pd : CFC.rpow σ β ∈ pdSet (ℋ := ℋ_aux) :=
    (pdSet_membership_certificate _).2
      (IsStrictlyPositive.rpow σ β ((pdSet_membership_certificate σ).1 hσ))
  have hP_sa : IsSelfAdjoint (CFC.rpow σ β) :=
    IsSelfAdjoint.of_nonneg CFC.rpow_nonneg
  have hP_unit : IsUnit (CFC.rpow σ β) :=
    ((pdSet_membership_certificate _).1 hP_pd).isUnit
  have h_eq : CFC.rpow σ β * ρ * CFC.rpow σ β =
      star (CFC.rpow σ β) * ρ * CFC.rpow σ β := by rw [hP_sa.star_eq]
  rw [h_eq]
  apply (pdSet_membership_certificate _).2
  exact hP_unit.isStrictlyPositive_star_left_conjugate_iff.mpr
    ((pdSet_membership_certificate ρ).1 hρ)
end Monotonicity
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open MeasureTheory QuantumChannel TensorProduct GeneralizedPerspectiveFunction
universe u₅
variable {ℋ : Type u₅} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ_aux : Type u₅} [Qudit ℋ_aux] [Nontrivial ℋ_aux] (α : ℝ) :
    ContinuousOn (Function.uncurry (fun (ρ σ : B ℋ_aux) =>
      (sandwichedQuasi α
        (ρ : L ℋ_aux)
        (σ : L ℋ_aux)).re))
      (pdSet (ℋ := ℋ_aux) ×ˢ pdSet (ℋ := ℋ_aux)) := by
  set β : ℝ := (1 - α) / (2 * α)
  -- Step 1: `(ρ, σ) ↦ σ^β * ρ * σ^β` is continuous, and its image lies in `pdSet`.
  have h_inner_cont :
      ContinuousOn (fun p : B ℋ_aux × B ℋ_aux =>
        CFC.rpow p.2 β * p.1 * CFC.rpow p.2 β)
        (pdSet (ℋ := ℋ_aux) ×ˢ pdSet (ℋ := ℋ_aux)) :=
    rpow_conj_continuousOn_pdSetLM β
  have h_inner_mem : ∀ p ∈ pdSet (ℋ := ℋ_aux) ×ˢ pdSet (ℋ := ℋ_aux),
      CFC.rpow p.2 β * p.1 * CFC.rpow p.2 β ∈ pdSet (ℋ := ℋ_aux) := by
    rintro ⟨ρ, σ⟩ ⟨hρ, hσ⟩
    exact rpow_conj_mem_pdSetLM β hρ hσ
  -- Step 2: compose the one-variable result with the inner map.
  have h_pow_cont :
      ContinuousOn
        (fun p : B ℋ_aux × B ℋ_aux =>
          CFC.rpow (CFC.rpow p.2 β * p.1 * CFC.rpow p.2 β) α)
        (pdSet (ℋ := ℋ_aux) ×ˢ pdSet (ℋ := ℋ_aux)) :=
    (rpow_continuousOn_pdSetLM (ℋ_aux := ℋ_aux) α).comp h_inner_cont h_inner_mem
  -- Step 3: `Tr` and `Re` are continuous.
  have h_trace_cont : Continuous (fun A : B ℋ_aux => (traceCLM A).re) :=
    Complex.continuous_re.comp traceCLM.continuous
  have h_final :
      ContinuousOn
        (fun p : B ℋ_aux × B ℋ_aux =>
          (traceCLM (CFC.rpow (CFC.rpow p.2 β * p.1 * CFC.rpow p.2 β) α)).re)
        (pdSet (ℋ := ℋ_aux) ×ˢ pdSet (ℋ := ℋ_aux)) :=
    h_trace_cont.comp_continuousOn h_pow_cont
  refine h_final.congr ?_
  rintro ⟨ρ, σ⟩ ⟨hρ, hσ⟩
  dsimp only [traceCLM]
  simpa [β] using
    congrArg Complex.re (continuity_sandwichedQuasi_eq_clm_direct α ρ σ)
end SandwichedRenyiRelativeEntropy
