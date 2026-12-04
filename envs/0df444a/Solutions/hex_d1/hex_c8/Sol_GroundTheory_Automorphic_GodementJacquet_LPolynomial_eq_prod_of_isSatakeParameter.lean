-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.LPolynomial_eq_prod_of_isSatakeParameter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:24:43.57916+00:00
-- url     : https://prove2.me/submissions/5bd249c4-a6c0-4353-8e00-b8f34cb7a295

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
import Theorems.hex_61.hex_82.Thm_GroundTheory_Automorphic_GodementJacquet_isSchwartzBruhat_integralIndicator
import Theorems.hex_4b.hex_73.Thm_GroundTheory_Automorphic_GodementJacquet_zetaIntegral_sphericalCoeff
import Theorems.hex_21.hex_f3.Thm_GroundTheory_Automorphic_GodementJacquet_natDegree_prod_one_sub
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_75.hex_a0.Thm_GroundTheory_Automorphic_GodementJacquet_LPolynomial_spec
import Theorems.hex_83.hex_4d.Thm_GroundTheory_Automorphic_GodementJacquet_algebraMap_mem_laurentSubalgebra
import Theorems.hex_f7.hex_16.Thm_GroundTheory_Automorphic_GodementJacquet_dvd_of_inv_eq_laurent_div
import Theorems.hex_41.hex_05.Thm_GroundTheory_Automorphic_GodementJacquet_eval_div_algebraMap
import Theorems.hex_85.hex_58.Thm_GroundTheory_Automorphic_GodementJacquet_natDegree_LPolynomial_le
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_b3.hex_fa.Thm_GroundTheory_Automorphic_fixedProj_apply_act
import Theorems.hex_e0.hex_22.Thm_GroundTheory_Automorphic_fixedProj_apply_of_mem
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution [NeZero n] [π.IsIrreducible]
    (hπ : IsAdmissible π) (hK : fixedVectors π (integralGL F n) ≠ ⊥) (μ : Measure (GL (Fin n) F))
    [μ.IsHaarMeasure] {z : Fin n → ℂˣ} (hz : IsSatakeParameter π μ z) :
    LPolynomial π = ∏ i, (1 - C (z i : ℂ) * X) := by
  classical

  have hKc := isCompact_integralGL F n
  have hKo := isOpen_integralGL F n
  obtain ⟨v₀, hv₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨f0, hf0⟩ : ∃ f0 : Module.Dual ℂ (fixedVectors π (integralGL F n)), f0 ⟨v₀, hv₀⟩ = 1 := by
    have hne : (⟨v₀, hv₀⟩ : fixedVectors π (integralGL F n)) ≠ 0 :=
      fun h => h0 (congrArg Subtype.val h)
    have hnot : ¬ ∀ g : Module.Dual ℂ (fixedVectors π (integralGL F n)), g ⟨v₀, hv₀⟩ = 0 :=
      fun h => hne ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h)
    obtain ⟨g, hg⟩ := not_forall.1 hnot
    exact ⟨(g ⟨v₀, hv₀⟩)⁻¹ • g, by simp [hg]⟩
  set ℓ₀ : Module.Dual ℂ V := f0 ∘ₗ fixedProj π hπ.1 hKc hKo with hℓdef
  have hℓK : ∀ k ∈ integralGL F n, ∀ x, ℓ₀ (π k x) = ℓ₀ x := fun k hk x => by
    simp only [ℓ₀, LinearMap.coe_comp, Function.comp_apply, fixedProj_apply_act hπ.1 hKc hKo hk]
  have hℓs : ℓ₀ ∈ smoothVectors (Representation.dual π) :=
    mem_smoothVectors_of_mem_fixedVectors hKo (mem_fixedVectors_dual.2 hℓK)
  have hℓv : ℓ₀ v₀ = 1 := by
    have : fixedProj π hπ.1 hKc hKo v₀ = ⟨v₀, hv₀⟩ :=
      Subtype.ext (fixedProj_apply_of_mem hπ.1 hKc hKo hv₀)
    simp only [ℓ₀, LinearMap.coe_comp, Function.comp_apply, this, hf0]

  set Q : ℂ[X] := ∏ i, (1 - C (z i : ℂ) * X) with hQdef
  set c : ℂ := (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) with hcdef
  have hc : c ≠ 0 := by
    have : 0 < μ.real (integralGL F n : Set (GL (Fin n) F)) :=
      ENNReal.toReal_pos (hKo.measure_ne_zero μ ⟨1, (integralGL F n).one_mem⟩)
        hKc.measure_lt_top.ne
    rw [hcdef]
    exact_mod_cast this.ne'
  obtain ⟨s₀, hZ⟩ := zetaIntegral_sphericalCoeff hπ μ hz hv₀ hℓs hℓv
  have hQeval : ∀ x : ℂ, Q.eval x = ∏ i, (1 - (z i : ℂ) * x) := fun x => by
    simp [hQdef, eval_prod]
  have hmem : algebraMap ℂ[X] (RatFunc ℂ) (C c) / algebraMap ℂ[X] (RatFunc ℂ) Q ∈ zetaSet π μ := by
    refine ⟨integralIndicator F n, v₀, ℓ₀, isSchwartzBruhat_integralIndicator, hℓs, s₀,
      fun s hs => ?_⟩
    obtain ⟨hzs, hZs⟩ := hZ s hs
    have hQs : Q.eval (qs F s) ≠ 0 := by
      rw [hQeval]
      refine Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 fun h => ?_
      have := hzs i
      rw [← h, norm_one] at this
      exact lt_irrefl _ this
    rw [hZs, eval_div_algebraMap _ _ hQs, eval_C, hQeval, Finset.prod_inv_distrib, div_eq_mul_inv]

  obtain ⟨hP0, hP⟩ := LPolynomial_spec hπ μ
  obtain ⟨L, hL, hRL⟩ := (hP _).1 (Submodule.subset_span hmem)
  have hQ0 : Q.eval 0 = 1 := by simp [hQeval]
  have hdvd : Q ∣ LPolynomial π := by
    refine dvd_of_inv_eq_laurent_div (P := LPolynomial π) (P' := Q) (by rw [hQ0]; exact one_ne_zero)
      (L := algebraMap ℂ[X] (RatFunc ℂ) (C c⁻¹) * L)
      (Subalgebra.mul_mem _ (algebraMap_mem_laurentSubalgebra _) hL) ?_
    rw [mul_div_assoc, ← hRL, ← mul_div_assoc, ← map_mul, ← C_mul, inv_mul_cancel₀ hc, C_1, map_one,
      one_div]

  have hPn := natDegree_LPolynomial_le (π := π) hπ
  have hQn : Q.natDegree = n := natDegree_prod_one_sub z
  have hPne : LPolynomial π ≠ 0 := fun h => by rw [h, eval_zero] at hP0; exact zero_ne_one hP0
  have hQne : Q ≠ 0 := fun h => by rw [h, eval_zero] at hQ0; exact zero_ne_one hQ0
  obtain ⟨A, hA⟩ := hdvd
  have hAne : A ≠ 0 := fun h => hPne (by rw [hA, h, mul_zero])
  have hAdeg : A.natDegree = 0 := by
    have := natDegree_mul hQne hAne
    rw [← hA] at this
    omega
  rw [eq_C_of_natDegree_eq_zero hAdeg] at hA
  have hA0 := congrArg (eval 0) hA
  rw [eval_mul, eval_C, hP0, hQ0, one_mul] at hA0
  rw [hA, ← hA0, C_1, mul_one]
end GroundTheory.Automorphic.GodementJacquet
