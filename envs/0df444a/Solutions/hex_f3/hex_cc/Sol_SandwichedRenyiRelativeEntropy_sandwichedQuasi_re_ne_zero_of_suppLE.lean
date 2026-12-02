-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedQuasi_re_ne_zero_of_suppLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:38:58.886155+00:00
-- url     : https://prove2.me/submissions/749cb491-a3a8-4563-a879-6c73081cceeb

import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_1a.hex_9b.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Approximation
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Theorems.hex_b3.hex_f8.Thm_CFCTransport_cfc_rpow_toCLM
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_b3.hex_c1.Thm_QuantumEntropy_trace_re_pos_of_ne_zero
import Theorems.hex_86.hex_e4.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_eq_direct
import Theorems.hex_bc.hex_7c.Thm_TensorCFC_cfc_real_apply_eigenvector
import Theorems.hex_7c.hex_8d.Thm_TensorCFC_mem_spectrum_real_of_eigenvector
import Theorems.hex_4a.hex_17.Thm_TensorCFC_rpow_apply_eigenvector_linear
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
private lemma rpow_apply_eigenvector_clm_support {ℋ : Type*} [Qudit ℋ]
    (T : B ℋ) (hT : 0 ≤ T) (p : ℝ) (v : ℋ) (μ : ℝ)
    (hv : T v = (algebraMap ℝ ℂ μ) • v) (hμ : μ ∈ spectrum ℝ T) :
    CFC.rpow T p v = (algebraMap ℝ ℂ (μ ^ p)) • v := by
  letI : IsScalarTower ℝ ℂ (B ℋ) := RestrictScalars.isScalarTower ℝ ℂ (B ℋ)
  letI : IsScalarTower ℝ ℂ (L ℋ) := RestrictScalars.isScalarTower ℝ ℂ (L ℋ)
  have hμL : μ ∈ spectrum ℝ (T : L ℋ) := by
    rw [← spectrum.preimage_algebraMap ℂ (R := ℝ)] at hμ ⊢
    simpa only [ContinuousLinearMap.spectrum_eq] using hμ
  have hp := congrArg (fun A : B ℋ => A v)
    (CFCTransport.cfc_rpow_toCLM (T : L ℋ) p)
  change CFC.rpow (T : L ℋ) p v = CFC.rpow T p v at hp
  rw [← hp]
  exact TensorCFC.rpow_apply_eigenvector_linear (T : L ℋ)
    ((ContinuousLinearMap.coe_le_coe_iff _ _).mpr hT) p v μ hv hμL
end EigenvectorTransport
namespace SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
private lemma continuity_toCLM_toLinearMap
    {ℋ : Type u} [Qudit ℋ] (f : B ℋ) :
    (f : L ℋ).toContinuousLinearMap = f := by
  ext x
  rfl
private lemma continuity_rpow_toContinuousLinearMap
    {ℋ : Type u} [Qudit ℋ] (A : L ℋ) (p : ℝ) :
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
    {ℋ : Type u} [Qudit ℋ] (A : B ℋ) (p : ℝ) :
    ((CFC.rpow A p : B ℋ) : L ℋ) =
      CFC.rpow (A : L ℋ) p := by
  have h := continuity_rpow_toContinuousLinearMap (A : L ℋ) p
  rw [continuity_toCLM_toLinearMap] at h
  simpa using (congrArg ContinuousLinearMap.toLinearMap h).symm
private lemma continuity_sandwichedQuasi_eq_clm_direct
    {ℋ : Type u} [Qudit ℋ] (a : ℝ) (rho sigma : B ℋ) :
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
private lemma rpow_conj_nonneg
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ] (β : ℝ) {ρ σ : B ℋ}
    (hρ : 0 ≤ ρ) (_hσ : 0 ≤ σ) :
    (0 : B ℋ) ≤ CFC.rpow σ β * ρ * CFC.rpow σ β :=
  conjugate_nonneg_of_nonneg hρ CFC.rpow_nonneg
private lemma sandwichedQuasi_re_eq_zero_iff_clm
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα0 : 0 < α) {ρ σ : B ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) :
    (sandwichedQuasi α (ρ : L ℋ) (σ : L ℋ)).re = 0 ↔
      CFC.rpow σ ((1 - α) / (2 * α)) * ρ * CFC.rpow σ ((1 - α) / (2 * α)) = 0 := by
  set β : ℝ := (1 - α) / (2 * α) with hβ
  set M : B ℋ := CFC.rpow σ β * ρ * CFC.rpow σ β with hM
  have hM_nn : (0 : B ℋ) ≤ M := rpow_conj_nonneg β hρ hσ
  have hMα_nn : (0 : B ℋ) ≤ CFC.rpow M α := CFC.rpow_nonneg
  have hQ_eq : sandwichedQuasi α (ρ : L ℋ) (σ : L ℋ) =
      Tr ((CFC.rpow M α : B ℋ) : L ℋ) := by
    rw [continuity_sandwichedQuasi_eq_clm_direct]
  rw [hQ_eq]
  constructor
  · intro htr
    have hMα0 : CFC.rpow M α = 0 := by
      by_contra hne
      exact absurd htr (ne_of_gt (QuantumEntropy.trace_re_pos_of_ne_zero
        ((ContinuousLinearMap.coe_le_coe_iff _ _).mpr hMα_nn)
        (fun h => hne (by ext x; exact congrArg (fun A : L _ => A x) h))))
    have hαinv : α * (1 / α) = 1 := by rw [mul_one_div, div_self (ne_of_gt hα0)]
    have hcomp : CFC.rpow (CFC.rpow M α) (1 / α) = M := by
      have key := CFC.rpow_rpow_of_exponent_nonneg M α (1 / α) hα0.le (by positivity) hM_nn
      rw [hαinv, CFC.rpow_one M hM_nn] at key
      exact key
    rw [hMα0, CFC.zero_rpow (one_div_ne_zero (ne_of_gt hα0))] at hcomp
    exact hcomp.symm
  · intro hM0
    rw [hM0, CFC.zero_rpow (ne_of_gt hα0)]
    simp
private lemma inner_rpow_conj_of_eigenvectors
    {ℋ : Type u} [Qudit ℋ] {β : ℝ} {ρ σ : B ℋ}
    {u v : ℋ} {a b : ℝ}
    (hu : CFC.rpow σ β u = ((a : ℝ) : ℂ) • u)
    (hv : CFC.rpow σ β v = ((b : ℝ) : ℂ) • v)
    (hsym : (CFC.rpow σ β).IsSymmetric) :
    inner ℂ v ((CFC.rpow σ β * ρ * CFC.rpow σ β) u) =
      ((a : ℝ) : ℂ) * ((b : ℝ) : ℂ) * inner ℂ v (ρ u) := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hu,
      map_smul, map_smul, inner_smul_right,
      show inner ℂ v (CFC.rpow σ β (ρ u)) =
        inner ℂ (CFC.rpow σ β v) (ρ u) from (hsym v (ρ u)).symm,
      hv, inner_smul_left, Complex.conj_ofReal]
  ring
private lemma rpow_apply_eigenbasis
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ] {n : ℕ}
    {β : ℝ} {σ : B ℋ} (hσ : 0 ≤ σ)
    (b : OrthonormalBasis (Fin n) ℂ ℋ) (eig : Fin n → ℝ)
    (h_eig_apply : ∀ i, σ (b i) = ((eig i : ℝ) : ℂ) • b i) :
    ∀ i, CFC.rpow σ β (b i) = (((eig i) ^ β : ℝ) : ℂ) • b i := by
  intro i
  exact rpow_apply_eigenvector_clm_support σ hσ β (b i) (eig i) (h_eig_apply i)
    (TensorCFC.mem_spectrum_real_of_eigenvector (b.orthonormal.ne_zero i) (h_eig_apply i))
private lemma inner_eq_zero_of_rpow_conj_eq_zero
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ] {n : ℕ}
    {β : ℝ} {ρ σ : B ℋ} (hσ : 0 ≤ σ)
    (b : OrthonormalBasis (Fin n) ℂ ℋ) (eig : Fin n → ℝ)
    (h_eig_nn : ∀ i, 0 ≤ eig i)
    (h_eig_apply : ∀ i, σ (b i) = ((eig i : ℝ) : ℂ) • b i)
    (h_supp_zero : ∀ i j, (eig i = 0 ∨ eig j = 0) →
      inner ℂ (b j) (ρ (b i)) = (0 : ℂ))
    (hzre : CFC.rpow σ β * ρ * CFC.rpow σ β = 0) :
    ∀ i k, inner ℂ (b k) (ρ (b i)) = (0 : ℂ) := by
  have hS0b : ∀ i, CFC.rpow σ β (b i) = (((eig i) ^ β : ℝ) : ℂ) • b i :=
    rpow_apply_eigenbasis hσ b eig h_eig_apply
  have hS_nn : (0 : B ℋ) ≤ CFC.rpow σ β := CFC.rpow_nonneg
  have hSsym : (CFC.rpow σ β).IsSymmetric :=
    (IsSelfAdjoint.of_nonneg hS_nn).isSymmetric
  have hcoeff : ∀ i k, inner ℂ (b k) ((CFC.rpow σ β * ρ * CFC.rpow σ β) (b i)) =
      (((eig i) ^ β : ℝ) : ℂ) * (((eig k) ^ β : ℝ) : ℂ) *
        inner ℂ (b k) (ρ (b i)) :=
    fun i k => inner_rpow_conj_of_eigenvectors (hS0b i) (hS0b k) hSsym
  intro i k
  by_cases h : eig i = 0 ∨ eig k = 0
  · exact h_supp_zero i k h
  · push_neg at h
    have hi' : 0 < eig i := lt_of_le_of_ne (h_eig_nn i) (Ne.symm h.1)
    have hk' : 0 < eig k := lt_of_le_of_ne (h_eig_nn k) (Ne.symm h.2)
    have hc := hcoeff i k
    rw [hzre, ContinuousLinearMap.zero_apply, inner_zero_right] at hc
    have hne : (((eig i) ^ β : ℝ) : ℂ) * (((eig k) ^ β : ℝ) : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_mul]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (mul_pos
        (Real.rpow_pos_of_pos hi' β) (Real.rpow_pos_of_pos hk' β)))
    exact (mul_eq_zero.mp hc.symm).resolve_left hne
private lemma continuousLinearMap_eq_zero_of_inner_basis
    {ℋ : Type u} [Qudit ℋ] {n : ℕ} (ρ : B ℋ)
    (b : OrthonormalBasis (Fin n) ℂ ℋ)
    (hzero : ∀ i k, inner ℂ (b k) (ρ (b i)) = (0 : ℂ)) : ρ = 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.zero_apply]
  conv_lhs => rw [← b.sum_repr' x]
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul,
      show ρ (b i) = ∑ k, inner ℂ (b k) (ρ (b i)) • b k from
        (b.sum_repr' (ρ (b i))).symm]
  rw [show (∑ k, inner ℂ (b k) (ρ (b i)) • b k) = 0 from
      Finset.sum_eq_zero fun k _ => by rw [hzero i k, zero_smul]]
  rw [smul_zero]
private lemma sandwichedQuasi_re_ne_zero_of_suppLE_clm
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα_gt : 1 < α) {ρ σ : B ℋ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE
      (ρ : L ℋ)
      (σ : L ℋ))
    (hρ0 : ρ ≠ 0) :
    (sandwichedQuasi α
      (ρ : L ℋ)
      (σ : L ℋ)).re ≠ 0 := by
  intro hzre
  have hαpos : 0 < α := by linarith
  set β : ℝ := (1-α)/(2*α) with hβ
  rw [sandwichedQuasi_re_eq_zero_iff_clm hαpos hρ hσ] at hzre
  apply hρ0
  set n := Module.finrank ℂ ℋ with hn_def
  have hn : Module.finrank ℂ ℋ = n := rfl
  have hσ_pos : σ.IsPositive := (ContinuousLinearMap.nonneg_iff_isPositive σ).mp hσ
  have hσ_sym : σ.IsSymmetric := hσ_pos.isSymmetric
  have hρ_sym : ρ.IsSymmetric :=
    ((ContinuousLinearMap.nonneg_iff_isPositive ρ).mp hρ).isSymmetric
  set b := hσ_sym.eigenvectorBasis hn with hb
  set eig := hσ_sym.eigenvalues hn with heig
  have h_eig_nn : ∀ i, 0 ≤ eig i := fun i => hσ_pos.toLinearMap.nonneg_eigenvalues hn i
  have h_eig_apply : ∀ i, σ (b i) = ((eig i : ℝ):ℂ) • b i :=
    hσ_sym.apply_eigenvectorBasis hn
  have hb_ne : ∀ i, b i ≠ 0 := fun i => b.orthonormal.ne_zero i
  have h_ker : ∀ k, eig k = 0 → ρ (b k) = 0 :=
    fun k hk => hsupp (LinearMap.mem_ker.mpr (by
      change σ (b k) = 0
      rw [h_eig_apply k, hk]
      simp))
  have h_supp_zero : ∀ i j, (eig i = 0 ∨ eig j = 0) → inner ℂ (b j) (ρ (b i)) =
    (0:ℂ) := by
    intro i j hij
    rcases hij with hi | hj
    · rw [h_ker i hi]; simp
    · rw [show inner ℂ (b j) (ρ (b i)) = inner ℂ (ρ (b j)) (b i) from (hρ_sym (b j) (b
      i)).symm,
          h_ker j hj]; simp
  have hzero_all := inner_eq_zero_of_rpow_conj_eq_zero hσ b eig h_eig_nn
    h_eig_apply h_supp_zero hzre
  exact continuousLinearMap_eq_zero_of_inner_basis ρ b hzero_all
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα_gt : 1 < α) {ρ σ : L ℋ}
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hsupp : SupportLE ρ σ) (hρ0 : ρ ≠ 0) :
    (sandwichedQuasi α ρ σ).re ≠ 0 := by
  have hρc : (0 : B ℋ) ≤ ρ.toContinuousLinearMap :=
    (ContinuousLinearMap.coe_le_coe_iff _ _).mp (by simpa using hρ)
  have hσc : (0 : B ℋ) ≤ σ.toContinuousLinearMap :=
    (ContinuousLinearMap.coe_le_coe_iff _ _).mp (by simpa using hσ)
  have hρ0c : ρ.toContinuousLinearMap ≠ 0 := by
    intro h
    apply hρ0
    exact LinearMap.toContinuousLinearMap.injective h
  simpa using sandwichedQuasi_re_ne_zero_of_suppLE_clm hα_gt hρc hσc hsupp hρ0c
end SandwichedRenyiRelativeEntropy
