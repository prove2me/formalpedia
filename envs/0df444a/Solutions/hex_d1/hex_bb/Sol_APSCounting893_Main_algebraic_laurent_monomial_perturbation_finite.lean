-- Prove2me | solution 1 for APSCounting893.Main.algebraic_laurent_monomial_perturbation_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:14:35.538149+00:00
-- url     : https://prove2.me/submissions/fa03e772-76ed-4c10-a55d-b4ccbdb16e39

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Mathlib
import Theorems.hex_aa.hex_b7.Thm_APSCounting893_Main_characteristic_free_resultant_root_criterion
import Theorems.hex_39.hex_8d.Thm_APSCounting893_Main_normalized_resultant_foundation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma homogeneous_resultant_zero_iff_any_characteristic {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0<d i)
    (G : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i,(G i).IsHomogeneous (d i)) :
    homogeneousResultant d G=0 ↔
      ∃ x : Fin (n+1) → K,x≠0 ∧ ∀ i,MvPolynomial.eval x (G i)=0 := by
  exact characteristic_free_resultant_root_criterion d hd (universalResultant d)
    (Classical.epsilon_spec (normalized_resultant_foundation d hd).1) G hG
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma resultant_map_any_ring {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) R) :
    φ (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map φ (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : φ.comp (Int.castRingHom R)=Int.castRingHom S := by ext z; simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl
lemma finite_field_lifted_resultant_proof
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    (g : Polynomial ℤ) (hMonic : g.Monic)
    (hLift : g.map (Int.castRingHom (ZMod p))=f)
    (n : ℕ) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin n) (Polynomial ℤ)) :
    let κ : Polynomial ℤ →+* AdjoinRoot f :=
      Polynomial.eval₂RingHom (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f)
    κ ((homogeneousResultant d G) %ₘ g)=
      homogeneousResultant d (fun i => MvPolynomial.map κ (G i)) ∧
      ((homogeneousResultant d G) %ₘ g).natDegree<g.natDegree := by
  classical
  dsimp only
  let κ : Polynomial ℤ →+* (AdjoinRoot f) :=
    Polynomial.eval₂RingHom (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f)
  have hComposition : (AdjoinRoot.of f).comp
      (Int.castRingHom (ZMod p))=Int.castRingHom (AdjoinRoot f) := by
    ext z
    simp
  have hgRoot : Polynomial.eval₂ (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f) g=0 := by
    rw [←hComposition,←Polynomial.eval₂_map,hLift]
    exact AdjoinRoot.eval₂_root f
  have hRemainder := Polynomial.eval₂_modByMonic_eq_self_of_root
    (p:=homogeneousResultant d G) hgRoot
  refine ⟨hRemainder.trans (resultant_map_any_ring κ d G),?_⟩
  apply Polynomial.natDegree_modByMonic_lt _ hMonic
  intro hgOne
  rw [hgOne,Polynomial.map_one] at hLift
  apply hf.not_isUnit
  rw [←hLift]
  exact isUnit_one
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma homogeneous_resultant_pure_powers_any_ring {K : Type} [CommRing K] {n : ℕ}
    (d : Fin (n+1) → ℕ) (hd : ∀ i,0<d i) :
    homogeneousResultant d (fun i=>(MvPolynomial.X i : MvPolynomial (Fin (n+1)) K)^d i)=1 := by
  classical
  let delta : ResultantVNP.CoeffVar d → ℤ := fun v=>if v.2.1=Finsupp.single v.1 (d v.1) then 1 else 0
  have hCoeff (v : ResultantVNP.CoeffVar d) :
      ((MvPolynomial.X v.1 : MvPolynomial (Fin (n+1)) K)^d v.1).coeff v.2.1=
        Int.castRingHom K (delta v) := by
    simp [MvPolynomial.coeff_X_pow,delta,eq_comm]
  unfold homogeneousResultant
  simp_rw [hCoeff]
  have hComp := MvPolynomial.eval₂_comp_left (Int.castRingHom K) (RingHom.id ℤ) delta (universalResultant d)
  simp only [RingHom.comp_id,MvPolynomial.eval₂_id] at hComp
  have hValue : MvPolynomial.eval₂ (Int.castRingHom K)
      (fun v=>Int.castRingHom K (delta v)) (universalResultant d)=
      Int.castRingHom K (MvPolynomial.eval delta (universalResultant d)) := by
    simpa only [Function.comp_def] using hComp.symm
  rw [hValue]
  have hNormalize := (Classical.epsilon_spec (normalized_resultant_foundation d hd).1).2.1
  change MvPolynomial.eval delta (universalResultant d)=1 at hNormalize
  rw [hNormalize,map_one]
end APSCounting893.Main
end Component_2

section Component_3

set_option autoImplicit false
namespace APSCounting893.Main

lemma polynomial_zero_of_eval_zero_off_zero {K : Type*} [Field K] [Infinite K]
    (p : Polynomial K) (hp : ∀ s : K, s ≠ 0 → p.eval s = 0) : p = 0 := by
  have hh : Polynomial.X * p = 0 := Polynomial.zero_of_eval_zero _ (by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · simp [hp s hs])
  exact (mul_eq_zero.mp hh).resolve_left Polynomial.X_ne_zero

end APSCounting893.Main
end Component_3

section Component_4

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma any_characteristic_map_polynomial_constant_specialization {K : Type} [CommRing K] {σ : Type}
    (s : K) (p : MvPolynomial σ K) :
    MvPolynomial.map (Polynomial.evalRingHom s) (MvPolynomial.map Polynomial.C p) = p := by
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map]
  exact Polynomial.eval_C

lemma any_characteristic_resultant_monomial_perturbation_ne_zero {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i, 0 < d i)
    (G : Fin (n+1) → MvPolynomial (Fin (n+1)) K) (hG : ∀ i, (G i).IsHomogeneous (d i)) :
    homogeneousResultant d (fun i => MvPolynomial.map Polynomial.C (G i) +
      MvPolynomial.C Polynomial.X * MvPolynomial.X i ^ d i) ≠ (0 : Polynomial K) := by
  classical
  let A : Fin (n+1) → MvPolynomial (Fin (n+1)) (Polynomial K) := fun i =>
    MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (G i) + MvPolynomial.X i ^ d i
  let P : Polynomial K := homogeneousResultant d A
  have hP0 : P.eval 0 = 1 := by
    change (Polynomial.evalRingHom 0) (homogeneousResultant d A) = 1
    rw [resultant_map_any_ring]
    have hA : (fun i => MvPolynomial.map (Polynomial.evalRingHom (0 : K)) (A i)) =
        (fun i => MvPolynomial.X i ^ d i) := by
      funext i
      simp [A,any_characteristic_map_polynomial_constant_specialization]
    rw [hA,homogeneous_resultant_pure_powers_any_ring d hd]
  obtain ⟨s,hs,hPs⟩ : ∃ s : K, s ≠ 0 ∧ P.eval s ≠ 0 := by
    by_contra h
    push Not at h
    have hz := polynomial_zero_of_eval_zero_off_zero P h
    rw [hz,Polynomial.eval_zero] at hP0
    exact zero_ne_one hP0
  have hPspec : P.eval s = homogeneousResultant d (fun i => MvPolynomial.C s * G i + MvPolynomial.X i ^ d i) := by
    change (Polynomial.evalRingHom s) (homogeneousResultant d A) = _
    rw [resultant_map_any_ring]
    apply congrArg (homogeneousResultant d)
    funext i
    simp [A,any_characteristic_map_polynomial_constant_specialization]
  intro hzero
  have hres : homogeneousResultant d (fun i => G i + MvPolynomial.C s⁻¹ * MvPolynomial.X i ^ d i) = 0 := by
    have he := congrArg (Polynomial.evalRingHom s⁻¹) hzero
    rw [map_zero,resultant_map_any_ring] at he
    have hB : (fun i : Fin (n+1) => MvPolynomial.map (Polynomial.evalRingHom s⁻¹)
        (MvPolynomial.map Polynomial.C (G i) +
          MvPolynomial.C Polynomial.X * MvPolynomial.X i ^ d i)) =
        (fun i => G i + MvPolynomial.C s⁻¹ * MvPolynomial.X i ^ d i) := by
      funext i
      simp [any_characteristic_map_polynomial_constant_specialization]
    rw [hB] at he
    exact he
  have hhom (i : Fin (n+1)) : (G i + MvPolynomial.C s⁻¹ * MvPolynomial.X i ^ d i).IsHomogeneous (d i) := by
    apply (hG i).add
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (n+1)) s⁻¹).mul
      (MvPolynomial.isHomogeneous_X_pow i (d i))
  obtain ⟨x,hx,hroots⟩ := (homogeneous_resultant_zero_iff_any_characteristic d hd _ hhom).mp hres
  have hsroots (i : Fin (n+1)) : MvPolynomial.eval x (MvPolynomial.C s * G i + MvPolynomial.X i ^ d i) = 0 := by
    have hh := congrArg (fun z : K => s*z) (hroots i)
    simp only [map_add,map_mul,MvPolynomial.eval_C,map_pow,MvPolynomial.eval_X,mul_zero,mul_add] at hh ⊢
    simpa only [← mul_assoc,mul_inv_cancel₀ hs,one_mul] using hh
  have hhom' (i : Fin (n+1)) : (MvPolynomial.C s * G i + MvPolynomial.X i ^ d i).IsHomogeneous (d i) := by
    apply MvPolynomial.IsHomogeneous.add _ (MvPolynomial.isHomogeneous_X_pow _ _)
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (n+1)) s).mul (hG i)
  apply hPs
  rw [hPspec]
  exact (homogeneous_resultant_zero_iff_any_characteristic d hd _ hhom').mpr ⟨x,hx,hsroots⟩

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main.LaurentValuationData
lemma parameter_order {K : Type} [Field K] (D : LaurentValuationData K) :
    D.valuation D.parameter.val=1 := by
  change D.valuation (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
    (HahnSeries.single (1 : ℤ) (1 : K)))=1
  rw [D.base_order,HahnSeries.orderTop_single one_ne_zero,WithTop.map_coe]
  norm_num
@[simp] lemma residue_parameter {K : Type} [Field K] (D : LaurentValuationData K) :
    D.residue D.parameter=0 := by
  apply (D.residue_positive D.parameter).mpr
  rw [parameter_order]
  norm_num
lemma polynomial_map_residue {K : Type} [Field K] (D : LaurentValuationData K) (p : Polynomial K) :
    D.residue (D.polynomialMap p)=p.eval 0 := by
  have he : D.residue.comp D.polynomialMap=Polynomial.evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [polynomialMap]
    · simp [polynomialMap]
  exact RingHom.congr_fun he p
lemma polynomial_to_laurent_constant {K : Type} [Field K] (c : K) :
    algebraMap (Polynomial K) (LaurentSeries K) (Polynomial.C c)=HahnSeries.C c := by
  change algebraMap (Polynomial K) (LaurentSeries K) (algebraMap K (Polynomial K) c)=_
  rw [HahnSeries.algebraMap_apply',
    ←IsScalarTower.algebraMap_apply K (Polynomial K) (PowerSeries K)]
  simp only [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self,RingHom.id_apply,HahnSeries.ofPowerSeries_C]
lemma polynomial_to_laurent_X {K : Type} [Field K] :
    algebraMap (Polynomial K) (LaurentSeries K) Polynomial.X=HahnSeries.single (1 : ℤ) (1 : K) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  exact RatFunc.coe_X
lemma polynomial_map_underlying {K : Type} [Field K] (D : LaurentValuationData K) :
    D.ring.subtype.comp D.polynomialMap=
      (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).comp
        (algebraMap (Polynomial K) (LaurentSeries K)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      coefficient_val,polynomial_to_laurent_constant]
    rfl
  · simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      polynomial_to_laurent_X]
    rfl
lemma polynomial_map_injective {K : Type} [Field K] (D : LaurentValuationData K) :
    Function.Injective D.polynomialMap := by
  have hBase : Function.Injective (algebraMap (Polynomial K) (LaurentSeries K)) := by
    have he : algebraMap (Polynomial K) (LaurentSeries K)=
        (algebraMap (RatFunc K) (LaurentSeries K)).comp (algebraMap (Polynomial K) (RatFunc K)) := by
      apply RingHom.ext
      intro p
      exact IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K) p
    rw [he]
    exact (algebraMap (RatFunc K) (LaurentSeries K)).injective.comp
      (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have h := (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).injective.comp hBase
  have hComp : Function.Injective (D.ring.subtype.comp D.polynomialMap) := by
    rw [polynomial_map_underlying]
    exact h
  exact fun x y hxy => hComp (congrArg D.ring.subtype hxy)
end APSCounting893.Main.LaurentValuationData
end Component_5

section Component_6

set_option autoImplicit false
set_option maxHeartbeats 4000000
open MvPolynomial
namespace APSCounting893.Main

lemma homogeneousComponent_mul_homogeneous {K : Type*} [CommSemiring K] {σ : Type*}
    (p f : MvPolynomial σ K) {d D : ℕ} (hf : f.IsHomogeneous d) (hD : d ≤ D) :
    homogeneousComponent D (p * f) = homogeneousComponent (D-d) p * f := by
  classical
  letI := MvPolynomial.gradedAlgebra (σ := σ) (R := K)
  have hh := DirectSum.coe_decompose_mul_of_right_mem_of_le
    (MvPolynomial.homogeneousSubmodule σ K) (a := p) hf hD
  change (MvPolynomial.decomposition.decompose' (p*f) D : MvPolynomial σ K) =
    (MvPolynomial.decomposition.decompose' p (D-d) : MvPolynomial σ K) * f at hh
  simpa only [MvPolynomial.decomposition.decompose'_apply] using hh

lemma coordinate_power_mem_of_no_projective_root {K : Type*} [Field K] [IsAlgClosed K]
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K)
    (hroot : ∀ x : Fin n → K, (∀ i, MvPolynomial.eval x (f i) = 0) → x = 0)
    (j : Fin n) : ∃ N : ℕ, 0 < N ∧ MvPolynomial.X j ^ N ∈ Ideal.span (Set.range f) := by
  classical
  let I := Ideal.span (Set.range f)
  have hr : MvPolynomial.X j ∈ I.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K)]
    intro x hx
    have hz : x = 0 := hroot x (fun i => by
      simpa only [MvPolynomial.aeval_eq_eval] using hx (f i) (Ideal.subset_span ⟨i, rfl⟩))
    simp [hz]
  obtain ⟨N, hN⟩ := hr
  exact ⟨N+1, Nat.succ_pos _, by
    rw [pow_succ]
    exact I.mul_mem_right _ hN⟩

lemma large_monomial_mem_of_coordinate_powers {K : Type*} [CommSemiring K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (N : Fin n → ℕ)
    (hN : ∀ i, 0 < N i ∧ MvPolynomial.X i ^ N i ∈ I)
    (e : Fin n →₀ ℕ) (he : (∑ i, (N i - 1)) < e.degree) :
    MvPolynomial.monomial e (1 : K) ∈ I := by
  classical
  have hi : ∃ i, N i ≤ e i := by
    by_contra h
    push Not at h
    have hh : (∑ i, e i) ≤ ∑ i, (N i - 1) :=
      Finset.sum_le_sum (fun i _ => by have := h i; omega)
    rw [Finsupp.degree_eq_sum] at he
    omega
  obtain ⟨i, hi⟩ := hi
  have hle : Finsupp.single i (N i) ≤ e := Finsupp.single_le_iff.mpr hi
  have hm : MvPolynomial.monomial e (1 : K) =
      MvPolynomial.monomial (e - Finsupp.single i (N i)) 1 * MvPolynomial.X i ^ N i := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
      tsub_add_cancel_of_le hle, one_mul]
  rw [hm]
  exact I.mul_mem_left _ (hN i).2

end APSCounting893.Main
end Component_6

section Component_7

set_option autoImplicit false
set_option maxHeartbeats 4000000
open MvPolynomial
namespace APSCounting893.Main

abbrev DegreeMonomial (n D : ℕ) := {e : Fin n →₀ ℕ // e.degree = D}

instance degreeMonomial_finite (n D : ℕ) : Finite (DegreeMonomial n D) := by
  apply Finite.of_injective
    (fun e : DegreeMonomial n D => fun i : Fin n =>
      (⟨e.1 i, Nat.lt_succ_of_le (by
        have h := Finsupp.le_degree i e.1
        rw [e.2] at h
        exact h)⟩ : Fin (D+1)))
  intro a b h
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  exact congrArg Fin.val (congrFun h i)

noncomputable instance degreeMonomial_fintype (n D : ℕ) : Fintype (DegreeMonomial n D) :=
  Fintype.ofFinite _

lemma homogeneous_sum_monomials {K : Type*} [CommSemiring K] {n D : ℕ}
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous D) :
    p = ∑ e : DegreeMonomial n D, MvPolynomial.monomial e.1 (p.coeff e.1) := by
  classical
  ext a
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases ha : a.degree = D
  · let a' : DegreeMonomial n D := ⟨a,ha⟩
    rw [Finset.sum_eq_single a']
    · simp [a']
    · intro b hb hba
      have hb : a ≠ b.1 := by
        intro heq
        apply hba
        exact Subtype.ext heq.symm
      simp [Ne.symm hb]
    · simp
  · rw [hp.coeff_eq_zero ha]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hab : a ≠ b.1 := by intro h; exact ha (h ▸ b.2)
    simp [Ne.symm hab]

lemma eval₂_homogeneous_sum {K R : Type*} [CommSemiring K] [CommSemiring R]
    {n D : ℕ} (f : K →+* R) (x : Fin n → R)
    (p : MvPolynomial (Fin n) K) (hp : p.IsHomogeneous D) :
    MvPolynomial.eval₂ f x p =
      ∑ e : DegreeMonomial n D, f (p.coeff e.1) * ∏ i : Fin n, x i ^ e.1 i := by
  classical
  conv_lhs => rw [homogeneous_sum_monomials p hp]
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]
  apply Finset.sum_congr rfl
  intro e he
  congr 1
  exact Finsupp.prod_fintype _ _ (fun _ => by simp)

end APSCounting893.Main
end Component_7

section Component_8

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

abbrev BoundedDegreeMonomial (n D : ℕ) := {e : Fin n →₀ ℕ // e.degree ≤ D}

instance boundedDegreeMonomial_finite (n D : ℕ) : Finite (BoundedDegreeMonomial n D) := by
  apply Finite.of_injective (fun e : BoundedDegreeMonomial n D => fun i : Fin n =>
    (⟨e.1 i,Nat.lt_succ_of_le ((Finsupp.le_degree i e.1).trans e.2)⟩ : Fin (D+1)))
  intro a b h
  exact Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun h i)))

lemma finite_algebra_of_degree_lowering_relations {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (ξ : MvPolynomial (Fin n) K →ₐ[K] A) (hξ : Function.Surjective ξ)
    (N : Fin n → ℕ) (hN : ∀ i, 0 < N i)
    (p : Fin n → MvPolynomial (Fin n) K) (hp : ∀ i, (p i).totalDegree < N i)
    (hrel : ∀ i, ξ (MvPolynomial.X i) ^ N i = ξ (p i)) : Module.Finite K A := by
  classical
  let D := ∑ i, (N i - 1)
  let S : Set A := Set.range (fun e : BoundedDegreeMonomial n D => ξ (MvPolynomial.monomial e.1 1))
  let V := Submodule.span K S
  have hmono : ∀ d : ℕ, ∀ e : Fin n →₀ ℕ, e.degree = d → ξ (MvPolynomial.monomial e 1) ∈ V := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro e he
      by_cases heD : e.degree ≤ D
      · exact Submodule.subset_span ⟨⟨e,heD⟩,rfl⟩
      have hi : ∃ i, N i ≤ e i := by
        by_contra hh
        push Not at hh
        have hh' : e.degree ≤ D := by
          rw [Finsupp.degree_eq_sum]
          exact Finset.sum_le_sum (fun i _ => by have := hh i; omega)
        exact heD hh'
      obtain ⟨i,hi⟩ := hi
      let b := e - Finsupp.single i (N i)
      have hle : Finsupp.single i (N i) ≤ e := Finsupp.single_le_iff.mpr hi
      have hbe : b + Finsupp.single i (N i) = e := tsub_add_cancel_of_le hle
      have hdegree : b.degree + N i = e.degree := by
        have hh := congrArg Finsupp.degree hbe
        simpa only [map_add,Finsupp.degree_single] using hh
      have hprod : ξ (MvPolynomial.monomial e 1) = ξ (MvPolynomial.monomial b 1 * p i) := by
        have hh : MvPolynomial.monomial e (1 : K) = MvPolynomial.monomial b 1 * MvPolynomial.X i ^ N i := by
          rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul,hbe,one_mul]
        rw [hh,map_mul,map_pow,hrel,map_mul]
      rw [hprod]
      rw [(p i).as_sum,Finset.mul_sum,map_sum]
      apply Submodule.sum_mem
      intro a ha
      rw [MvPolynomial.monomial_mul,one_mul]
      have hm : ξ (MvPolynomial.monomial (b+a) ((p i).coeff a)) =
          (p i).coeff a • ξ (MvPolynomial.monomial (b+a) 1) := by
        simpa only [MvPolynomial.smul_monomial,smul_eq_mul,mul_one] using
          map_smul ξ ((p i).coeff a) (MvPolynomial.monomial (b+a) 1)
      rw [hm]
      apply Submodule.smul_mem
      apply ih (b+a).degree _ (b+a) rfl
      have hh := MvPolynomial.le_totalDegree ha
      change a.degree ≤ (p i).totalDegree at hh
      have hh' := hp i
      rw [map_add]
      omega
  have hV : V = ⊤ := by
    apply top_unique
    intro a ha
    obtain ⟨q,rfl⟩ := hξ a
    rw [q.as_sum,map_sum]
    apply Submodule.sum_mem
    intro e he
    have hh : ξ (MvPolynomial.monomial e (q.coeff e)) = q.coeff e • ξ (MvPolynomial.monomial e 1) := by
      simpa only [MvPolynomial.smul_monomial,smul_eq_mul,mul_one] using
        map_smul ξ (q.coeff e) (MvPolynomial.monomial e 1)
    rw [hh]
    exact V.smul_mem _ (hmono e.degree e rfl)
  have hfg : V.FG := Submodule.fg_span (Set.finite_range _)
  exact Module.Finite.of_fg_top (hV ▸ hfg)

end APSCounting893.Main
end Component_8

section Component_9

set_option autoImplicit false
set_option maxHeartbeats 4000000
open MvPolynomial
namespace APSCounting893.Main

lemma totalDegree_lt_of_top_component_zero {K : Type} [CommRing K] {n D : ℕ}
    (p : MvPolynomial (Fin n) K) (hD : 0 < D) (hp : p.totalDegree ≤ D)
    (hz : homogeneousComponent D p = 0) : p.totalDegree < D := by
  classical
  have hb : p.totalDegree ≤ D-1 := by
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro e he
    have hle := MvPolynomial.le_totalDegree he
    change e.degree ≤ p.totalDegree at hle
    have hne : e.degree ≠ D := by
      intro h
      have hh := congrArg (MvPolynomial.coeff e) hz
      rw [MvPolynomial.coeff_homogeneousComponent,if_pos h,MvPolynomial.coeff_zero] at hh
      exact (MvPolynomial.mem_support_iff.mp he) hh
    change e.degree ≤ D-1
    omega
  omega

lemma homogeneousComponent_mul_left {K : Type} [CommRing K] {n : ℕ}
    (p f : MvPolynomial (Fin n) K) {d D : ℕ} (hp : p.IsHomogeneous (D-d)) (hd : d ≤ D) :
    homogeneousComponent D (p*f) = p * homogeneousComponent d f := by
  rw [mul_comm,homogeneousComponent_mul_homogeneous f p hp (Nat.sub_le _ _),
    Nat.sub_sub_self hd,mul_comm]

end APSCounting893.Main
end Component_9

section Component_10

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma finite_quotient_of_no_top_form_roots {K : Type} [Field K] [IsAlgClosed K]
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K) (d : Fin m → ℕ)
    (hdeg : ∀ j, (f j).totalDegree ≤ d j)
    (hroot : ∀ x : Fin n → K, (∀ j, MvPolynomial.eval x (homogeneousComponent (d j) (f j)) = 0) → x = 0) :
    Module.Finite K (MvPolynomial (Fin n) K ⧸ Ideal.span (Set.range f)) := by
  classical
  let H : Fin m → MvPolynomial (Fin n) K := fun j => homogeneousComponent (d j) (f j)
  let J := Ideal.span (Set.range H)
  choose N0 hN0 using coordinate_power_mem_of_no_projective_root H hroot
  let N : Fin n → ℕ := fun i => N0 i + ∑ j, d j
  have hN (i : Fin n) : 0 < N i := (hN0 i).1.trans_le (Nat.le_add_right _ _)
  have hdN (i : Fin n) (j : Fin m) : d j ≤ N i := by
    have hh := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => Nat.zero_le (d k)) (Finset.mem_univ j)
    dsimp [N]
    omega
  have hpow (i : Fin n) : MvPolynomial.X i ^ N i ∈ J := by
    dsimp only [N]
    rw [pow_add]
    exact J.mul_mem_right _ (hN0 i).2
  choose u hu using (fun i => Ideal.mem_span_range_iff_exists_fun.mp (hpow i))
  let g (i : Fin n) (j : Fin m) := homogeneousComponent (N i - d j) (u i j)
  have hgH (i : Fin n) : ∑ j, g i j * H j = MvPolynomial.X i ^ N i := by
    have hh := congrArg (homogeneousComponent (N i)) (hu i)
    rw [map_sum,homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X_pow _ _)] at hh
    have hH (j : Fin m) : (H j).IsHomogeneous (d j) := homogeneousComponent_isHomogeneous _ _
    simp_rw [homogeneousComponent_mul_homogeneous _ _ (hH _) (hdN i _)] at hh
    exact hh
  let p (i : Fin n) : MvPolynomial (Fin n) K := MvPolynomial.X i ^ N i - ∑ j, g i j * f j
  have hpdeg (i : Fin n) : (p i).totalDegree ≤ N i := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact le_of_eq (MvPolynomial.totalDegree_X_pow _ _)
    · apply (MvPolynomial.totalDegree_finsetSum _ _).trans
      apply Finset.sup_le
      intro j hj
      have hgdeg : (g i j).totalDegree ≤ N i - d j :=
        (homogeneousComponent_isHomogeneous (N i - d j) (u i j)).totalDegree_le
      have hmul := MvPolynomial.totalDegree_mul (g i j) (f j)
      have hfdeg := hdeg j
      have hdji := hdN i j
      omega
  have hptop (i : Fin n) : homogeneousComponent (N i) (p i) = 0 := by
    dsimp only [p]
    rw [map_sub,map_sum,homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X_pow _ _)]
    have hg (j : Fin m) : (g i j).IsHomogeneous (N i - d j) := homogeneousComponent_isHomogeneous _ _
    simp_rw [homogeneousComponent_mul_left _ _ (hg _) (hdN i _)]
    exact sub_eq_zero.mpr (hgH i).symm
  let I := Ideal.span (Set.range f)
  let ξ := Ideal.Quotient.mkₐ K I
  have hξf (j : Fin m) : ξ (f j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩)
  have hrel (i : Fin n) : ξ (MvPolynomial.X i) ^ N i = ξ (p i) := by
    simp only [p,map_sub,map_sum,map_mul,hξf,mul_zero,Finset.sum_const_zero,sub_zero,map_pow]
  exact finite_algebra_of_degree_lowering_relations ξ (Ideal.Quotient.mkₐ_surjective K I) N hN p
    (fun i => totalDegree_lt_of_top_component_zero (p i) (hN i) (hpdeg i) (hptop i)) hrel

end APSCounting893.Main
end Component_10

section Component_11

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma finite_zeroLocus_of_module_finite_quotient {K : Type} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [Module.Finite K (MvPolynomial (Fin n) K ⧸ I)] :
    (MvPolynomial.zeroLocus K I).Finite := by
  classical
  let A := MvPolynomial (Fin n) K ⧸ I
  let ξ := Ideal.Quotient.mkₐ K I
  let point : (A →ₐ[K] K) → (Fin n → K) := fun ρ i => ρ (ξ (MvPolynomial.X i))
  apply (Set.finite_range point).subset
  intro x hx
  let ρ : A →ₐ[K] K := Ideal.Quotient.liftₐ I (MvPolynomial.aeval x) hx
  refine ⟨ρ,?_⟩
  funext i
  change MvPolynomial.aeval (R := K) x (MvPolynomial.X i) = x i
  exact MvPolynomial.aeval_X x i

lemma finite_zeroLocus_of_no_top_form_roots {K : Type} [Field K] [IsAlgClosed K]
    {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K) (d : Fin m → ℕ)
    (hdeg : ∀ j, (f j).totalDegree ≤ d j)
    (hroot : ∀ x : Fin n → K, (∀ j, MvPolynomial.eval x (homogeneousComponent (d j) (f j)) = 0) → x = 0) :
    {x : Fin n → K | ∀ j, MvPolynomial.eval x (f j) = 0}.Finite := by
  letI := finite_quotient_of_no_top_form_roots f d hdeg hroot
  have hh := finite_zeroLocus_of_module_finite_quotient (Ideal.span (Set.range f))
  simpa only [MvPolynomial.zeroLocus_span,Set.forall_mem_range,MvPolynomial.aeval_eq_eval] using hh

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma algebraic_laurent_homogeneous_perturbation_no_root {K : Type} [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) {n : ℕ} (d : Fin (n+1) → ℕ)
    (hd : ∀ i,0<d i) (G : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i,(G i).IsHomogeneous (d i)) :
    ∀ x : Fin (n+1) → AlgebraicLaurentField K,
      (∀ i,MvPolynomial.eval x
        (MvPolynomial.map (LaurentValuationData.constantEmbedding K) (G i)+
          MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i)=0) → x=0 := by
  let E := AlgebraicLaurentField K
  let phi : Polynomial K →+* E := D.ring.subtype.comp D.polynomialMap
  have hPhiInj : Function.Injective phi := Subtype.val_injective.comp D.polynomial_map_injective
  have hPhiC (c:K) : phi (Polynomial.C c)=LaurentValuationData.constantEmbedding K c := by
    change (D.polynomialMap (Polynomial.C c)).val=_
    simp only [LaurentValuationData.polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      LaurentValuationData.coefficient_val]
  have hPhiX : phi Polynomial.X=D.parameter.val := by
    change (D.polynomialMap Polynomial.X).val=_
    simp only [LaurentValuationData.polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
  let F : Fin (n+1) → MvPolynomial (Fin (n+1)) E := fun i=>
    MvPolynomial.map (LaurentValuationData.constantEmbedding K) (G i)+
      MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i
  have hF (i:Fin (n+1)) : (F i).IsHomogeneous (d i) := by
    apply ((hG i).map _).add
    simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin (n+1)) D.parameter.val).mul
        (MvPolynomial.isHomogeneous_X_pow i (d i))
  have hResultant : homogeneousResultant d F≠0 := by
    have hNonzero := any_characteristic_resultant_monomial_perturbation_ne_zero d hd G hG
    have hMap : phi (homogeneousResultant d (fun i=>MvPolynomial.map Polynomial.C (G i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.X i^d i))=homogeneousResultant d F := by
      rw [resultant_map_any_ring]
      congr 1
      funext i
      simp only [map_add,map_mul,MvPolynomial.map_C,map_pow,MvPolynomial.map_X,hPhiX,F]
      congr 1
      rw [MvPolynomial.map_map]
      have hComp : phi.comp Polynomial.C=LaurentValuationData.constantEmbedding K := by
        ext c
        exact hPhiC c
      rw [hComp]
    intro hz
    apply hNonzero
    apply hPhiInj
    rw [hMap,hz,map_zero]
  intro x hx
  by_contra hX
  exact hResultant ((homogeneous_resultant_zero_iff_any_characteristic d hd F hF).mpr ⟨x,hX,hx⟩)
lemma algebraic_laurent_monomial_perturbation_finite_proof (K : Type) [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) (n : ℕ) (d : Fin (n+1) → ℕ)
    (hd : ∀ i,0<d i) (f : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hDegree : ∀ i,(f i).totalDegree≤d i) :
    {x : Fin (n+1) → AlgebraicLaurentField K | ∀ i,MvPolynomial.eval x
      (MvPolynomial.map (LaurentValuationData.constantEmbedding K) (f i)+
        MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i)=0}.Finite := by
  let E := AlgebraicLaurentField K
  let F : Fin (n+1) → MvPolynomial (Fin (n+1)) E := fun i=>
    MvPolynomial.map (LaurentValuationData.constantEmbedding K) (f i)+
      MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i
  have hBound (i:Fin (n+1)) : (F i).totalDegree≤d i := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro e he
      exact (MvPolynomial.le_totalDegree
        (MvPolynomial.support_map_subset (LaurentValuationData.constantEmbedding K) (f i) he)).trans (hDegree i)
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      simp only [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X_pow,zero_add,le_refl]
  have hTop (i:Fin (n+1)) : MvPolynomial.homogeneousComponent (d i) (F i)=
      MvPolynomial.map (LaurentValuationData.constantEmbedding K)
        (MvPolynomial.homogeneousComponent (d i) (f i))+
      MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i := by
    apply MvPolynomial.ext
    intro e
    simp only [F,MvPolynomial.coeff_homogeneousComponent,MvPolynomial.coeff_add,
      MvPolynomial.coeff_map,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X_pow]
    by_cases h:e.degree=d i
    · simp [h]
    · have hNot : e≠Finsupp.single i (d i) := by
        intro he
        exact h (by simp [he])
      simp [h,hNot,Ne.symm hNot]
  apply finite_zeroLocus_of_no_top_form_roots F d hBound
  intro x hx
  apply algebraic_laurent_homogeneous_perturbation_no_root D d hd
    (fun i=>MvPolynomial.homogeneousComponent (d i) (f i))
    (fun i=>MvPolynomial.homogeneousComponent_isHomogeneous _ _) x
  intro i
  rw [←hTop]
  exact hx i
end APSCounting893.Main
end Component_12

open APSCounting893.Main
theorem solution (K : Type) [Field K] [IsAlgClosed K]
    (D : LaurentValuationData K) (n : ℕ) (d : Fin (n+1) → ℕ)
    (hd : ∀ i,0<d i) (f : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hDegree : ∀ i,(f i).totalDegree≤d i) :
    {x : Fin (n+1) → AlgebraicLaurentField K | ∀ i,MvPolynomial.eval x
      (MvPolynomial.map (LaurentValuationData.constantEmbedding K) (f i)+
        MvPolynomial.C D.parameter.val*MvPolynomial.X i^d i)=0}.Finite := by
  exact algebraic_laurent_monomial_perturbation_finite_proof K D n d hd f hDegree

