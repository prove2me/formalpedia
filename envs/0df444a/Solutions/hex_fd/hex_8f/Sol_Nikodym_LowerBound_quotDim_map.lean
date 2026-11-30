-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:58:05.67654+00:00
-- url     : https://prove2.me/submissions/f17b3768-8b5e-4ff1-b21d-dbda417432de

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_5a.hex_fc.Thm_Nikodym_LowerBound_quotDim_of_ringKrullDim_eq
import Theorems.hex_70.hex_52.Thm_Nikodym_LowerBound_quotDim_top
import Theorems.hex_52.hex_1a.Thm_Nikodym_LowerBound_ringKrullDim_eq_of_isIntegral
import Theorems.hex_f6.hex_cb.Thm_Nikodym_LowerBound_ringKrullDim_mvPolynomial_fin_eq
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk


section
namespace Nikodym.LowerBound
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
namespace BaseChangePrime
variable {σ : Type*}
private theorem coeff_coeffProj (π : K' →ₗ[K] K) (m : σ →₀ ℕ) (g : MvPolynomial σ K') :
    MvPolynomial.coeff m (coeffProj π g) = π (MvPolynomial.coeff m g) := by
  classical
  rw [coeffProj, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, map_zero]
private theorem coeffProj_add (π : K' →ₗ[K] K) (g h : MvPolynomial σ K') :
    coeffProj π (g + h) = coeffProj π g + coeffProj π h := by
  ext m
  simp only [coeff_coeffProj, MvPolynomial.coeff_add, map_add]
private theorem coeffProj_zero (π : K' →ₗ[K] K) :
    coeffProj π (0 : MvPolynomial σ K') = 0 := by
  ext m
  simp only [coeff_coeffProj, MvPolynomial.coeff_zero, map_zero]
private theorem coeffProj_C (π : K' →ₗ[K] K) (c : K') :
    coeffProj π (MvPolynomial.C c : MvPolynomial σ K') = MvPolynomial.C (π c) := by
  classical
  ext m
  simp only [coeff_coeffProj, MvPolynomial.coeff_C]
  split_ifs <;> simp
private theorem coeffProj_map_mul (π : K' →ₗ[K] K) (f : MvPolynomial σ K)
    (g : MvPolynomial σ K') :
    coeffProj π (MvPolynomial.map (algebraMap K K') f * g) = f * coeffProj π g := by
  classical
  ext m
  simp only [coeff_coeffProj, MvPolynomial.coeff_mul, MvPolynomial.coeff_map, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
private theorem coeffProj_mul_mem (π : K' →ₗ[K] K) (I : Ideal (MvPolynomial σ K))
    {g : MvPolynomial σ K'} (hg : g ∈ I.map (MvPolynomial.map (algebraMap K K')))
    (a : MvPolynomial σ K') : coeffProj π (a * g) ∈ I := by
  have hg' : g ∈ Submodule.span (MvPolynomial σ K')
      (MvPolynomial.map (algebraMap K K') '' (I : Set (MvPolynomial σ K))) := hg
  refine Submodule.span_induction
    (p := fun x _ ↦ ∀ a : MvPolynomial σ K', coeffProj π (a * x) ∈ I) ?_ ?_ ?_ ?_ hg' a
  · rintro x ⟨f, hf, rfl⟩ a
    rw [mul_comm, coeffProj_map_mul]
    exact I.mul_mem_right _ hf
  · intro a
    rw [mul_zero, coeffProj_zero]
    exact I.zero_mem
  · intro x y _ _ hx hy a
    rw [mul_add, coeffProj_add]
    exact I.add_mem (hx a) (hy a)
  · intro b x _ hx a
    rw [smul_eq_mul, ← mul_assoc]
    exact hx (a * b)
private theorem coeffProj_mem_of_mem_map (π : K' →ₗ[K] K) (I : Ideal (MvPolynomial σ K))
    {g : MvPolynomial σ K'} (hg : g ∈ I.map (MvPolynomial.map (algebraMap K K'))) :
    coeffProj π g ∈ I := by
  simpa using coeffProj_mul_mem π I hg 1
variable {τ : Type*}
private theorem aeval_map_eq_map_aeval (y : τ → MvPolynomial σ K) (r : MvPolynomial τ K) :
    MvPolynomial.aeval (fun i ↦ MvPolynomial.map (algebraMap K K') (y i))
        (MvPolynomial.map (algebraMap K K') r) =
      MvPolynomial.map (algebraMap K K') (MvPolynomial.aeval y r) := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hp]
private theorem coeffProj_aeval_map (π : K' →ₗ[K] K) (y : τ → MvPolynomial σ K)
    (q : MvPolynomial τ K') :
    coeffProj π (MvPolynomial.aeval (fun i ↦ MvPolynomial.map (algebraMap K K') (y i)) q) =
      MvPolynomial.aeval y (coeffProj π q) := by
  induction q using MvPolynomial.induction_on' with
  | monomial u c =>
    have h : (MvPolynomial.monomial u c : MvPolynomial τ K') =
        MvPolynomial.map (algebraMap K K') (MvPolynomial.monomial u 1) * MvPolynomial.C c := by
      rw [MvPolynomial.map_monomial, map_one, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    rw [h, coeffProj_map_mul, coeffProj_C, map_mul, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.aeval_C, aeval_map_eq_map_aeval, MvPolynomial.algebraMap_eq,
      MvPolynomial.algebraMap_eq, coeffProj_map_mul, coeffProj_C]
  | add p q hp hq =>
    simp only [map_add, coeffProj_add, hp, hq]
end BaseChangePrime
section RatFunc
open Polynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial
end RatFunc
end Nikodym.LowerBound
end

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
open BaseChangePrime
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) :
    quotDim (I.map (MvPolynomial.map (algebraMap K K'))) = quotDim I := by
  by_cases hI : I = ⊤
  · subst hI
    rw [Ideal.map_top, quotDim_top, quotDim_top]
  set ι : MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K' :=
    MvPolynomial.map (algebraMap K K') with hι
  obtain ⟨s, -, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_quotient I hI
  -- the dimension of `P ⧸ I` is `s`
  have hdimI : ringKrullDim (MvPolynomial (Fin d) K ⧸ I) = s := by
    letI : Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin d) K ⧸ I) := g.toRingHom.toAlgebra
    haveI : Algebra.IsIntegral (MvPolynomial (Fin s) K) (MvPolynomial (Fin d) K ⧸ I) :=
      ⟨hgint⟩
    haveI : FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial (Fin d) K ⧸ I) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hginj
    rw [ringKrullDim_eq_of_isIntegral (R := MvPolynomial (Fin s) K),
      ringKrullDim_mvPolynomial_fin_eq]
  -- lift the parameters to `P`
  choose y hy using fun i ↦ Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  set G : MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin d) K := MvPolynomial.aeval y with hG
  have hgG : ∀ r, g r = Ideal.Quotient.mk I (G r) := by
    intro r
    have h : g = (Ideal.Quotient.mkₐ K I).comp G :=
      MvPolynomial.algHom_ext fun i ↦ by simp [hG, hy]
    rw [h]
    rfl
  -- the base-changed normalization
  set G' : MvPolynomial (Fin s) K' →ₐ[K'] MvPolynomial (Fin d) K' :=
    MvPolynomial.aeval (fun i ↦ ι (y i)) with hG'
  set g' : MvPolynomial (Fin s) K' →ₐ[K'] MvPolynomial (Fin d) K' ⧸ I.map ι :=
    (Ideal.Quotient.mkₐ K' (I.map ι)).comp G' with hg'
  have hG'G : ∀ r, G' (MvPolynomial.map (algebraMap K K') r) = ι (G r) := fun r ↦
    aeval_map_eq_map_aeval y r
  -- `g'` is injective
  have hg'inj : Function.Injective g' := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    have hq' : G' q ∈ I.map ι := Ideal.Quotient.eq_zero_iff_mem.mp hq
    have key : ∀ π : K' →ₗ[K] K, coeffProj π q = 0 := by
      intro π
      apply hginj
      rw [map_zero, hgG, ← coeffProj_aeval_map, Ideal.Quotient.eq_zero_iff_mem]
      exact coeffProj_mem_of_mem_map π I hq'
    let b := Module.Basis.ofVectorSpace K K'
    ext m
    rw [MvPolynomial.coeff_zero]
    refine b.ext_elem_iff.mpr fun j ↦ ?_
    rw [map_zero, Finsupp.zero_apply, ← b.coord_apply, ← coeff_coeffProj, key,
      MvPolynomial.coeff_zero]
  -- `g'` is integral
  have hg'int :
      (g' : MvPolynomial (Fin s) K' →+* MvPolynomial (Fin d) K' ⧸ I.map ι).IsIntegral := by
    letI : Algebra (MvPolynomial (Fin s) K') (MvPolynomial (Fin d) K' ⧸ I.map ι) :=
      g'.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin d) K ⧸ I) := g.toRingHom.toAlgebra
    let ψ : MvPolynomial (Fin d) K ⧸ I →+* MvPolynomial (Fin d) K' ⧸ I.map ι :=
      Ideal.quotientMap (I.map ι) ι Ideal.le_comap_map
    have hcomp : (algebraMap (MvPolynomial (Fin s) K') (MvPolynomial (Fin d) K' ⧸ I.map ι)).comp
        (MvPolynomial.map (algebraMap K K')) =
          ψ.comp (algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin d) K ⧸ I)) := by
      refine RingHom.ext fun r ↦ ?_
      change g' (MvPolynomial.map (algebraMap K K') r) = ψ (g r)
      rw [hgG, Ideal.quotientMap_mk, hg', AlgHom.comp_apply, hG'G]
      rfl
    have hX : ∀ j, IsIntegral (MvPolynomial (Fin s) K')
        (Ideal.Quotient.mk (I.map ι) (MvPolynomial.X j)) := fun j ↦ by
      have h := IsIntegral.map_of_comp_eq _ ψ hcomp
        (hgint (Ideal.Quotient.mk I (MvPolynomial.X j)))
      have hXj : ι (MvPolynomial.X j) = MvPolynomial.X j := MvPolynomial.map_X _ _
      rwa [Ideal.quotientMap_mk, hXj] at h
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change IsIntegral (MvPolynomial (Fin s) K') _
    induction f using MvPolynomial.induction_on with
    | C c =>
      have h : Ideal.Quotient.mk (I.map ι) (MvPolynomial.C c) =
          algebraMap (MvPolynomial (Fin s) K') (MvPolynomial (Fin d) K' ⧸ I.map ι)
            (MvPolynomial.C c) := by
        change _ = g' (MvPolynomial.C c)
        rw [hg', AlgHom.comp_apply, hG', MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        rfl
      rw [h]
      exact isIntegral_algebraMap
    | add p q hp hq =>
      rw [map_add]
      exact hp.add hq
    | mul_X p j hp =>
      rw [map_mul]
      exact hp.mul (hX j)
  -- the dimension of `P' ⧸ I.map ι` is `s`
  have hdim' : ringKrullDim (MvPolynomial (Fin d) K' ⧸ I.map ι) = s := by
    letI : Algebra (MvPolynomial (Fin s) K') (MvPolynomial (Fin d) K' ⧸ I.map ι) :=
      g'.toRingHom.toAlgebra
    haveI : Algebra.IsIntegral (MvPolynomial (Fin s) K') (MvPolynomial (Fin d) K' ⧸ I.map ι) :=
      ⟨hg'int⟩
    haveI : FaithfulSMul (MvPolynomial (Fin s) K') (MvPolynomial (Fin d) K' ⧸ I.map ι) :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hg'inj
    rw [ringKrullDim_eq_of_isIntegral (R := MvPolynomial (Fin s) K'),
      ringKrullDim_mvPolynomial_fin_eq]
  rw [quotDim_of_ringKrullDim_eq hdim', quotDim_of_ringKrullDim_eq hdimI]
end Nikodym.LowerBound
