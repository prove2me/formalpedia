-- Prove2me | solution 1 for APSCounting893.Main.generator_sampled_resultant_coefficient_zero_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T09:23:12.120005+00:00
-- url     : https://prove2.me/submissions/c3c8c551-d1e7-4e33-b245-4aac65d4f3d3

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Finsupp.Fin
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Theorems.hex_a5.hex_85.Thm_APSCounting893_Main_circuit_formal_degree_metadata
import Theorems.hex_4d.hex_7a.Thm_APSCounting893_Main_finite_extension_resultant_coefficient_zero_in_ch
import Theorems.hex_4c.hex_7e.Thm_APSCounting893_Main_generator_basis_auxiliary_form_degree
import Theorems.hex_25.hex_c4.Thm_APSCounting893_Main_generator_sampled_input_grid_values
import Theorems.hex_39.hex_44.Thm_APSCounting893_Main_native_sampled_circuit_input_data
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma option_right_monomial {R σ:Type} [CommSemiring R] (m:Option σ →₀ ℕ) (r:R) :
    optionEquivRight R σ (monomial m r)=monomial m.some (Polynomial.monomial (m none) r) := by
  rw [optionEquivRight_apply,aeval_monomial,Finsupp.prod_option_index]
  · rw [MvPolynomial.monomial_eq,←Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,Option.elim_none,
      Option.elim_some,map_mul,mul_assoc]
    simp only [mul_comm,map_finsuppProd,map_pow]
    rfl
  · simp
  · intros;rw [pow_add]
lemma option_right_coefficient {R σ:Type} [CommSemiring R]
    (n:Option σ →₀ ℕ) (P:MvPolynomial (Option σ) R) :
    ((optionEquivRight R σ P).coeff n.some).coeff (n none)=P.coeff n := by
  induction P using MvPolynomial.induction_on' generalizing n with
  | monomial m r=>
    classical
    rw [option_right_monomial]
    simp only [MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,apply_ite,Polynomial.coeff_zero]
    by_cases hm:m=n
    · simp [hm]
    · rw [if_neg hm]
      by_cases hSome:m.some=n.some
      · rw [if_pos hSome,Polynomial.coeff_monomial]
        have hNone:m none≠n none := by
          intro hNone
          apply hm
          apply Finsupp.ext
          intro i
          cases i with
          | none=>exact hNone
          | some i=>exact congrArg (fun e:σ →₀ ℕ=>e i) hSome
        simp only [hNone,ite_false]
      · rw [if_neg hSome,Polynomial.coeff_zero]
  | add P Q hP hQ=>
    simp only [map_add,MvPolynomial.coeff_add,Polynomial.coeff_add,hP,hQ]
lemma option_right_coefficient_aux {R σ:Type} [CommSemiring R]
    (e:σ →₀ ℕ) (P:MvPolynomial (Option σ) R) (k:ℕ) :
    ((optionEquivRight R σ P).coeff e).coeff k=P.coeff (e.optionElim k) := by
  simpa using option_right_coefficient (e.optionElim k) P
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
noncomputable def finitePolynomialCoefficientEquiv (R:Type) [CommSemiring R] (n:ℕ) :
    MvPolynomial (Fin (n+1)) R ≃ₐ[R] MvPolynomial (Fin n) (Polynomial R) :=
  (MvPolynomial.renameEquiv R (_root_.finSuccEquiv n)).trans (MvPolynomial.optionEquivRight R (Fin n))
lemma finite_polynomial_coefficient_equiv_coeff {R:Type} [CommSemiring R] (n:ℕ)
    (P:MvPolynomial (Fin (n+1)) R) (e:Fin n →₀ ℕ) (k:ℕ) :
    ((finitePolynomialCoefficientEquiv R n P).coeff e).coeff k=P.coeff (e.cons k) := by
  change ((optionEquivRight R (Fin n) (rename (_root_.finSuccEquiv n) P)).coeff e).coeff k=_
  rw [option_right_coefficient_aux]
  have hMap:(e.cons k).mapDomain (_root_.finSuccEquiv n)=e.optionElim k := by
    apply Finsupp.ext
    intro i
    cases i <;> simp
  rw [←hMap,MvPolynomial.coeff_rename_mapDomain _ (_root_.finSuccEquiv n).injective]
lemma finite_polynomial_coefficient_degree_lt (n B:ℕ) (hB:0 < B)
    (P:MvPolynomial (Fin (n+1)) ℤ)
    (hSupport:∀m∈P.support,∀i,m i < B) (e:Fin n →₀ ℕ) :
    ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree < B := by
  by_cases hZero:(finitePolynomialCoefficientEquiv ℤ n P).coeff e=0
  · simpa only [hZero,Polynomial.natDegree_zero] using hB
  · have hCoeff:((finitePolynomialCoefficientEquiv ℤ n P).coeff e).coeff
        ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree≠0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hZero
    rw [finite_polynomial_coefficient_equiv_coeff] at hCoeff
    have hh:=hSupport _ (MvPolynomial.mem_support_iff.mpr hCoeff) 0
    simpa using hh
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_monomial {K : Type} [CommRing K] {n : ℕ}
    (u : Fin n →₀ ℕ) (r : ℕ) (a : K) :
    flattenPolynomialParameter (MvPolynomial.monomial u (Polynomial.monomial r a)) =
      MvPolynomial.monomial (u.cons r) a := by
  classical
  rw [flattenPolynomialParameter,MvPolynomial.eval₂Hom_monomial]
  simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
    MvPolynomial.monomial_eq,Finsupp.prod_pow]
  rw [Fin.prod_univ_succ]
  simp only [Finsupp.cons_zero,Finsupp.cons_succ]
  ring
lemma flatten_polynomial_parameter_coeff {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) (u : Fin n →₀ ℕ) (r : ℕ) :
    (flattenPolynomialParameter p).coeff (u.cons r) = (p.coeff u).coeff r := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,Polynomial.coeff_add] at hp hq ⊢
    rw [hp,hq]
  | monomial v a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,
        Polynomial.coeff_add] at ha hb ⊢
      rw [ha,hb]
    | monomial j a =>
      rw [flatten_polynomial_parameter_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
      by_cases huv : v = u
      · subst v
        by_cases hj : j = r
        · subst j
          simp
        · have hne : u.cons j ≠ u.cons r := by
            intro h
            exact hj (congrArg (fun e : Fin (n+1) →₀ ℕ => e 0) h)
          simp [hne,hj,Ne.symm hj,Polynomial.coeff_monomial]
      · have hne : v.cons j ≠ u.cons r := by
          intro h
          apply huv
          ext i
          exact congrArg (fun e : Fin (n+1) →₀ ℕ => e i.succ) h
        simp [hne,huv,Ne.symm huv]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_polynomial_coefficient_equiv_flatten {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) :
    finitePolynomialCoefficientEquiv R n (flattenPolynomialParameter p) = p := by
  ext u r
  rw [finite_polynomial_coefficient_equiv_coeff,flatten_polynomial_parameter_coeff]
lemma generator_auxiliary_flatten_eq_equiv_symm {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) :
    flattenPolynomialParameter p = (finitePolynomialCoefficientEquiv R n).symm p := by
  apply (finitePolynomialCoefficientEquiv R n).injective
  rw [finite_polynomial_coefficient_equiv_flatten,AlgEquiv.apply_symm_apply]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 500000
open MvPolynomial
namespace APSCounting893.Main

lemma homogenizeAll_coefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (d : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.map f (homogenizeAll d p)=homogenizeAll d (MvPolynomial.map f p) := by
  classical
  unfold homogenizeAll
  rw [map_sum]
  simp only [MvPolynomial.map_monomial,MvPolynomial.coeff_map]
  apply (Finset.sum_subset (MvPolynomial.support_map_subset f p) ?_).symm
  intro e he hne
  have hz : f (p.coeff e)=0 := by
    by_contra hn
    exact hne (by simpa only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] using hn)
  rw [hz]
  exact MvPolynomial.monomial_zero

end APSCounting893.Main
end Component_5

section Component_6
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliaryEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryEquation F c alpha i)=
      auxiliaryEquation (fun j => MvPolynomial.map f (F j)) (fun j => f (c j)) (fun j => f (alpha j)) i := by
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun g => MvPolynomial.map g (F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]


lemma auxiliaryHForm_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (lambda : Fin (n+1) → K) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryHForm lambda)=auxiliaryHForm (fun j => f (lambda j)) := by
  simp [auxiliaryHForm,map_sum]

end APSCounting893.Main
end Component_6

section Component_7
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliaryPerturbedEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (degrees : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryPerturbedEquation F c alpha degrees i)=
      auxiliaryPerturbedEquation (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) degrees i := by
  simp only [auxiliaryPerturbedEquation,map_add,homogenizeAll_coefficient_map,auxiliaryEquation_map,
    map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X]

lemma homogeneousResultant_coefficient_map {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) K) :
    f (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map f (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : f.comp (Int.castRingHom K)=Int.castRingHom L := by ext z;simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl

lemma auxiliaryResultant_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lambda : Fin (n+1) → K) (degrees : Fin (n+(n+1)) → ℕ) :
    MvPolynomial.map f (auxiliaryResultant F c alpha lambda degrees)=
      auxiliaryResultant (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) (fun j => f (lambda j)) degrees := by
  unfold auxiliaryResultant
  rw [homogeneousResultant_coefficient_map]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,auxiliaryHForm_map]
  · simp only [Fin.lastCases_castSucc,auxiliaryPerturbedEquation_map]

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Classical in
noncomputable def sampleBasisPolynomial (K : Type) [CommRing K]
    (xs : List ℤ) (b j : ℕ) : Polynomial K :=
  Polynomial.ofFn b (fun r => (((xs[j*b+r.val]?).getD 0) : K))
lemma sample_basis_polynomial_coeff (K : Type) [CommRing K]
    (xs : List ℤ) (b j r : ℕ) :
    (sampleBasisPolynomial K xs b j).coeff r =
      if r < b then (((xs[j*b+r]?).getD 0) : K) else 0 := by
  classical
  unfold sampleBasisPolynomial
  by_cases hr : r < b
  · rw [if_pos hr,Polynomial.ofFn_coeff_eq_val_of_lt (n:=b) (i:=r) _ hr]
  · rw [if_neg hr,Polynomial.ofFn_coeff_eq_zero_of_ge (n:=b) (i:=r) _ (by omega)]
lemma sample_basis_polynomial_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) (xs : List ℤ) (b j : ℕ) :
    Polynomial.map phi (sampleBasisPolynomial R xs b j) = sampleBasisPolynomial S xs b j := by
  ext r
  rw [Polynomial.coeff_map,sample_basis_polynomial_coeff,sample_basis_polynomial_coeff]
  split_ifs <;> simp

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) {n : ℕ} (p : MvPolynomial (Fin n) (Polynomial R)) :
    MvPolynomial.map phi (flattenPolynomialParameter p) =
      flattenPolynomialParameter (MvPolynomial.map (Polynomial.mapRingHom phi) p) := by
  classical
  ext e
  obtain ⟨u,r,he⟩ : ∃ (u : Fin n →₀ ℕ) (r : ℕ),e=u.cons r :=
    ⟨e.tail,e 0,(Finsupp.cons_tail e).symm⟩
  subst e
  rw [MvPolynomial.coeff_map,flatten_polynomial_parameter_coeff,
    flatten_polynomial_parameter_coeff,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
lemma generator_basis_auxiliary_form_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) {n : ℕ} (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (xs : List ℤ) (b : ℕ) (d : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1)+1)) :
    let paramsR := sampleBasisPolynomial R xs b
    let paramsS := sampleBasisPolynomial S xs b
    let formsR : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial R)) :=
      Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => paramsR (n+n+j.val)))
        (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j))
          (fun j => paramsR j.val) (fun j => paramsR (n+j.val)) d)
    let formsS : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial S)) :=
      Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => paramsS (n+n+j.val)))
        (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (MvPolynomial.map phi (F j)))
          (fun j => paramsS j.val) (fun j => paramsS (n+j.val)) d)
    MvPolynomial.map (MvPolynomial.map (Polynomial.mapRingHom phi)) (formsR i) = formsS i := by
  classical
  dsimp only
  have hComp : (Polynomial.mapRingHom phi).comp (Polynomial.C : R →+* Polynomial R) =
      (Polynomial.C : S →+* Polynomial S).comp phi := by
    ext a
    simp
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,auxiliaryHForm_map,Polynomial.coe_mapRingHom,sample_basis_polynomial_map]
  · simp only [Fin.lastCases_castSucc,auxiliaryPerturbedEquation_map,
      Polynomial.coe_mapRingHom,sample_basis_polynomial_map,MvPolynomial.map_map,hComp]
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma field_auxiliary_homogenize_homogeneous {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d) :
    (homogenizeAll d p).IsHomogeneous d := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  apply MvPolynomial.isHomogeneous_monomial
  rw [map_add,Finsupp.degree_single,Finsupp.degree_mapDomain,Finsupp.degree_eq_sum]
  have hsum : (∑ i : Fin n,e i)=e.sum (fun _ k=>k):=
    (e.sum_fintype (fun _ k=>k) (fun _=>rfl)).symm
  rw [hsum]
  exact Nat.sub_add_cancel ((MvPolynomial.le_totalDegree he).trans hd)

lemma field_auxiliary_separating_homogeneous {K : Type} [CommRing K] {n : ℕ}
    (lambda : Fin (n+1) → K) : (auxiliaryHForm lambda).IsHomogeneous 2 := by
  classical
  unfold auxiliaryHForm
  apply MvPolynomial.IsHomogeneous.add
  · apply MvPolynomial.IsHomogeneous.sub
    · simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin (n+(n+1)+1)) (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) K)).mul
          (MvPolynomial.isHomogeneous_X_pow (0 : Fin (n+(n+1)+1)) 2)
    · have hlin : (∑ j : Fin (n+1),MvPolynomial.C (MvPolynomial.C (lambda j) : MvPolynomial (Fin 4) K)*
          MvPolynomial.X (j.natAdd n).succ).IsHomogeneous 1 := by
        apply MvPolynomial.IsHomogeneous.sum
        intro j hj
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin (n+(n+1)+1)) (MvPolynomial.C (lambda j) : MvPolynomial (Fin 4) K)).mul
            (MvPolynomial.isHomogeneous_X (MvPolynomial (Fin 4) K) (j.natAdd n).succ)
      exact (MvPolynomial.isHomogeneous_X (MvPolynomial (Fin 4) K) (0 : Fin (n+(n+1)+1))).mul hlin
  · apply MvPolynomial.IsHomogeneous.sum
    intro j hj
    simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin (n+(n+1)+1)) (MvPolynomial.X (1 : Fin 4)^(j.val+1) : MvPolynomial (Fin 4) K)).mul
        (MvPolynomial.isHomogeneous_X_pow j.succ 2)

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.FieldGeometry
open MvPolynomial
lemma coefficient_map_totalDegree_le {R S sigma : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial sigma R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset f p he)

lemma affineLineEquations_degree_bound
    {K : Type} [Field K] (F : ReducedMap K) (c alpha : Affine K F.n)
    (i : Fin ((F.n+1)+F.n)) :
    (affineLineEquations F.toRawMap c alpha i).totalDegree ≤ F.d := by
  classical
  have hd : 1 ≤ F.d := by have := F.degree_ge_two; omega
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [affineLineEquations, Fin.addCases_left]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · simpa only [totalDegree_X] using hd
    · apply (totalDegree_rename_le _ _).trans
      apply (coefficient_map_totalDegree_le
        (Polynomial.C : K →+* Polynomial K) (F.F j)).trans
      exact F.degree_bound j
  · simp only [affineLineEquations, Fin.addCases_right]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · simpa only [totalDegree_X] using hd
      · apply (totalDegree_mul _ _).trans
        simpa only [totalDegree_C, totalDegree_X, zero_add] using hd
    · simpa only [totalDegree_C] using Nat.zero_le F.d
end APSCounting893.Main.FieldGeometry
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma generator_auxiliary_affine_degree
    {K : Type} [CommRing K] [Nontrivial K] {n : ℕ} (F : Fin (n+1) → MvPolynomial (Fin n) K)
    (c alpha : Fin n → K) (D : ℕ) (hD : 1 ≤ D)
    (hF : ∀ j,(F j).totalDegree ≤ D) (i : Fin (n+(n+1))) :
    (auxiliaryEquation F c alpha i).totalDegree ≤ D := by
  classical
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · simpa only [totalDegree_X] using hD
    · exact (totalDegree_rename_le _ _).trans
        ((FieldGeometry.coefficient_map_totalDegree_le _ _).trans (hF j))
  · simp only [Fin.addCases_right]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · simpa only [totalDegree_X] using hD
      · apply (totalDegree_mul _ _).trans
        simpa only [totalDegree_C,totalDegree_X,zero_add] using hD
    · simpa only [totalDegree_C] using Nat.zero_le D
lemma generator_auxiliary_perturbed_homogeneous
    {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (D : ℕ) (hD : 1 ≤ D) (hF : ∀ j,(F j).totalDegree ≤ D)
    (i : Fin (n+(n+1))) :
    (auxiliaryPerturbedEquation F c alpha (fun _ => D) i).IsHomogeneous D := by
  unfold auxiliaryPerturbedEquation
  apply MvPolynomial.IsHomogeneous.add
  · exact field_auxiliary_homogenize_homogeneous _ D
      (generator_auxiliary_affine_degree F c alpha D hD hF i)
  · simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin (n+(n+1)+1))
        (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) K)).mul
        (MvPolynomial.isHomogeneous_X_pow i.succ D)
end APSCounting893.Main
end Component_12

section Component_13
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

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma generator_auxiliary_resultant_reduction
    {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (c alpha : Fin n → Polynomial R) (lam : Fin (n+1) → Polynomial R)
    (d : Fin (n+(n+1)) → ℕ) (rho : Polynomial R →+* S) :
    let forms : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial R)) :=
      Fin.lastCases (auxiliaryHForm lam)
        (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j)) c alpha d)
    let U := fun i => MvPolynomial.map
      (finitePolynomialCoefficientEquiv R 4).symm.toRingEquiv.toRingHom (forms i)
    MvPolynomial.map rho
      (finitePolynomialCoefficientEquiv R 4 (homogeneousResultant (Fin.lastCases 2 d) U)) =
      auxiliaryResultant (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
        (fun j => rho (c j)) (fun j => rho (alpha j)) (fun j => rho (lam j)) d := by
  classical
  dsimp only
  let E := finitePolynomialCoefficientEquiv R 4
  let forms : Fin (n+(n+1)+1) →
      MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial R)) :=
    Fin.lastCases (auxiliaryHForm lam)
      (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j)) c alpha d)
  let U := fun i => MvPolynomial.map E.symm.toRingEquiv.toRingHom (forms i)
  have hBack (q : MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial R))) :
      MvPolynomial.map E.toRingEquiv.toRingHom (MvPolynomial.map E.symm.toRingEquiv.toRingHom q) = q := by
    rw [MvPolynomial.map_map]
    have hId : E.toRingEquiv.toRingHom.comp E.symm.toRingEquiv.toRingHom = RingHom.id _ := by
      apply RingHom.ext
      intro p
      exact E.apply_symm_apply p
    rw [hId,MvPolynomial.map_id]
  have hResult : E (homogeneousResultant (Fin.lastCases 2 d) U) =
      auxiliaryResultant (fun j => MvPolynomial.map Polynomial.C (F j)) c alpha lam d := by
    rw [show E (homogeneousResultant (Fin.lastCases 2 d) U) =
      E.toRingEquiv.toRingHom (homogeneousResultant (Fin.lastCases 2 d) U) from rfl]
    rw [resultant_map_any_ring]
    change homogeneousResultant (Fin.lastCases 2 d)
      (fun i => MvPolynomial.map E.toRingEquiv.toRingHom
        (MvPolynomial.map E.symm.toRingEquiv.toRingHom (forms i))) = _
    simp only [hBack]
    rfl
  change MvPolynomial.map rho (E (homogeneousResultant (Fin.lastCases 2 d) U)) = _
  rw [hResult,auxiliaryResultant_map]
  simp only [MvPolynomial.map_map]
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Turing.MultiTapeTM
lemma generator_sampled_resultant_coefficient_language_proof
    (N D B : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hD : ComputableTidilyInPolyTime D encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        let x := frame (C.encode++encodeList encodeInt xs)++b.bits
        let delta := 2^(C.gates.length+1)
        N x=n+(n+1) → D x=delta →
        (∀ i,i<n+(n+1) → degree (x,i)=delta) → degree (x,n+(n+1))=2 →
        N x+1≤x.length → 5≤x.length →
        (b+(n+(n+1))+1)*(∑ i : Fin (n+(n+1)+1),
          ∏ q∈Finset.univ.erase i,Fin.lastCases 2 (fun _ : Fin (n+(n+1)) => delta) q)<B x →
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          (∀ j,(F j).totalDegree≤delta) →
          ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),
            f.Monic → 0<f.natDegree →
            let rho : Polynomial ℤ →+* AdjoinRoot f :=
              (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
            let params := fun j => rho (sampleBasisPolynomial ℤ xs b j)
            let R := auxiliaryResultant (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
              (fun j : Fin n => params j.val) (fun j : Fin n => params (n+j.val))
              (fun j : Fin (n+1) => params (n+n+j.val)) (fun _ => delta)
            ∀ t : ℕ,
              L (pairWord (frame x++t.bits) (encodeNat p++encodeList encodeNat
                ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
                R.coeff (Finsupp.equivFunOnFinite.symm
                  (fun i : Fin 4 => t/(B x)^i.val%B x))=0 := by
  classical
  obtain ⟨G,c,h,source,hBits,hHeight,hPositive,hSource,hGrid⟩ :=
    generator_sampled_input_grid_values B hB
  obtain ⟨L,hL,hCore⟩ := finite_extension_resultant_coefficient_zero_in_ch
    4 G N D B degree source 63169 c h hBits hHeight hPositive hN hD hB hDegree hSource
  refine ⟨L,hL,?_⟩
  intro n C xs b hOutput hValid hNoDiv
  try dsimp only
  let x := frame (C.encode++encodeList encodeInt xs)++b.bits
  let delta := 2^(C.gates.length+1)
  intro hNv hDv hDeg hDegLast hLen hFive hBound F hFQ hFD p hp f hf hfDeg
  try dsimp only
  let params := sampleBasisPolynomial ℤ xs b
  let forms : Fin (n+(n+1)+1) →
      MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℤ)) :=
    Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => params (n+n+j.val)))
      (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j))
        (fun j => params j.val) (fun j => params (n+j.val)) (fun _ => delta))
  let U := fun i => MvPolynomial.map
    (finitePolynomialCoefficientEquiv ℤ 4).symm.toRingEquiv.toRingHom (forms i)
  let deg : Fin (n+(n+1)+1) → ℕ := Fin.lastCases 2 (fun _ => delta)
  have hDelta : 2≤delta := by
    dsimp [delta]
    exact Nat.le_self_pow (by omega) 2
  have hDegEq (i : Fin (n+(n+1)+1)) : degree (x,i.val)=deg i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.val_last,deg,Fin.lastCases_last] using hDegLast
    · simpa only [Fin.coe_castSucc,deg,Fin.lastCases_castSucc] using hDeg j.val j.isLt
  have hDegPos (i : Fin (n+(n+1)+1)) : 0<deg i := by
    refine Fin.lastCases (by simp [deg]) (fun j => ?_) i
    simpa only [deg,Fin.lastCases_castSucc] using (by omega : 0<delta)
  have hSumPos : 0<∑ i : Fin (n+(n+1)+1),∏ q∈Finset.univ.erase i,deg q := by
    apply Finset.sum_pos'
    · intro i hi
      exact Nat.zero_le _
    · refine ⟨0,Finset.mem_univ _,?_⟩
      exact Finset.prod_pos (fun q hq => hDegPos q)
  have hHB : b+(n+(n+1))+1<B x :=
    (Nat.le_mul_of_pos_right _ hSumPos).trans_lt hBound
  have hBpos : 0<B x := (Nat.zero_le _).trans_lt hHB
  have hFormDegree (i : Fin (n+(n+1)+1)) (e) : ((U i).coeff e).totalDegree≤b+(n+(n+1))+1 := by
    dsimp only [U]
    rw [MvPolynomial.coeff_map]
    change ((finitePolynomialCoefficientEquiv ℤ 4).symm ((forms i).coeff e)).totalDegree≤_
    rw [←generator_auxiliary_flatten_eq_equiv_symm]
    exact generator_basis_auxiliary_form_degree ℤ F xs b (fun _ => delta) i e
  have hHom (i : Fin (n+(n+1)+1)) : (U i).IsHomogeneous (degree (x,i.val)) := by
    rw [hDegEq]
    apply MvPolynomial.IsHomogeneous.map
    change (forms i).IsHomogeneous (deg i)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [forms,deg,Fin.lastCases_last] using field_auxiliary_separating_homogeneous
        (fun j : Fin (n+1) => params (n+n+j.val))
    · simpa only [forms,deg,Fin.lastCases_castSucc] using
        generator_auxiliary_perturbed_homogeneous
          (fun j => MvPolynomial.map Polynomial.C (F j))
          (fun j => params j.val) (fun j => params (n+j.val)) delta (by omega)
          (fun j => (FieldGeometry.coefficient_map_totalDegree_le Polynomial.C (F j)).trans (hFD j)) j
  have hCoreX := hCore x p hp f hf hfDeg
  rw [hNv] at hCoreX
  have hPos (i : ℕ) (hi : i≤n+(n+1)) : 0<degree (x,i) := by
    exact (hDegEq ⟨i,by omega⟩).symm ▸ hDegPos ⟨i,by omega⟩
  have hUpper (i : ℕ) (hi : i≤n+(n+1)) : degree (x,i)≤D x := by
    rw [hDv,hDegEq ⟨i,by omega⟩]
    refine Fin.lastCases (by simpa only [deg,Fin.lastCases_last] using hDelta)
      (fun j => by simp only [deg,Fin.lastCases_castSucc];rfl) (⟨i,by omega⟩ : Fin (n+(n+1)+1))
  have hInputGrid (a : Fin ((B x)^5+1)) (i : Fin (n+(n+1)+1))
      (t : Fin ((D x+2)^(n+(n+1)+1))) :
      rationalNodeValue G (source (frame x++a.val.bits,(i.val,t.val))) =
        MvPolynomial.eval (fun v : Fin 5 => ((a.val : ℚ)+1)^((B x)^v.val))
          (MvPolynomial.map (Int.castRingHom ℚ)
            ((U i).coeff (Finsupp.equivFunOnFinite.symm
              (fun v : Fin (n+(n+1)+1) => t.val/(D x+2)^v.val%(D x+2))))) := by
    let e : Fin (n+(n+1)+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun v : Fin (n+(n+1)+1) => t.val/(delta+2)^v.val%(delta+2))
    let formsQ : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℚ)) :=
      Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => sampleBasisPolynomial ℚ xs b (n+n+j.val)))
        (auxiliaryPerturbedEquation
          (fun j => MvPolynomial.map Polynomial.C
            (circuitPolynomials .rational C (Fin.cast hOutput.symm j)))
          (fun j => sampleBasisPolynomial ℚ xs b j.val)
          (fun j => sampleBasisPolynomial ℚ xs b (n+j.val)) (fun _ => delta))
    have hMap : MvPolynomial.map (Int.castRingHom ℚ) ((U i).coeff e) =
        flattenPolynomialParameter ((formsQ i).coeff e) := by
      dsimp only [U]
      rw [MvPolynomial.coeff_map]
      change MvPolynomial.map (Int.castRingHom ℚ)
        ((finitePolynomialCoefficientEquiv ℤ 4).symm ((forms i).coeff e)) = _
      rw [←generator_auxiliary_flatten_eq_equiv_symm,
        flatten_polynomial_parameter_map,←MvPolynomial.coeff_map]
      have hm := generator_basis_auxiliary_form_map (Int.castRingHom ℚ) F xs b (fun _ => delta) i
      simp only [hFQ] at hm
      change MvPolynomial.map (MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ)))
        (forms i)=formsQ i at hm
      exact congrArg (fun q : MvPolynomial (Fin (n+(n+1)+1))
        (MvPolynomial (Fin 4) (Polynomial ℚ)) => flattenPolynomialParameter (q.coeff e)) hm
    have hSupport : ∀ e'∈(MvPolynomial.map (Int.castRingHom ℚ) ((U i).coeff e)).support,
        ∀ v,e' v<B x := by
      intro e' he v
      exact ((MvPolynomial.le_degreeOf_of_mem_support v he).trans
        ((MvPolynomial.degreeOf_le_totalDegree _ v).trans
          ((FieldGeometry.coefficient_map_totalDegree_le _ _).trans (hFormDegree i e)))).trans_lt hHB
    have hg := hGrid n C xs b hOutput hValid hNoDiv i t.val
    change (∀ e'∈(flattenPolynomialParameter ((formsQ i).coeff e)).support,∀v,e' v<B x) →
      ∀ a : ℕ,rationalNodeValue G (source (frame x++a.bits,(i.val,t.val))) =
        MvPolynomial.eval (fun v : Fin 5 => ((a+1 : ℕ) : ℚ)^((B x)^v.val))
          (flattenPolynomialParameter ((formsQ i).coeff e)) at hg
    rw [←hMap] at hg
    have hh := hg hSupport a.val
    simpa only [hDv,x,e,delta,Nat.cast_add,Nat.cast_one] using hh
  have hBound' : ∃ H : ℕ,(∀ i e,((U i).coeff e).totalDegree≤H) ∧
      H*(∑ i : Fin (n+(n+1)+1),∏ q∈Finset.univ.erase i,degree (x,q.val))<B x := by
    refine ⟨b+(n+(n+1))+1,hFormDegree,?_⟩
    simpa only [hDegEq] using hBound
  have hLength : n+(n+1)+1≤x.length := by simpa only [hNv] using hLen
  have hFinal := hCoreX U hLength hFive hBpos hPos hUpper hHom hBound' hInputGrid
  have hDegFun : (fun i : Fin (n+(n+1)+1) => degree (x,i.val))=deg := funext hDegEq
  rw [hDegFun] at hFinal
  intro t
  rw [hFinal t]
  have hR := generator_auxiliary_resultant_reduction F (fun j => params j.val)
    (fun j => params (n+j.val)) (fun j => params (n+n+j.val)) (fun _ => delta)
    ((AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
  exact Iff.of_eq (congrArg (fun q : MvPolynomial (Fin 4) (AdjoinRoot f) => q.coeff
    (Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => t/(B x)^i.val%B x))=0) hR)
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma encodeNat_length_pos (n : ℕ) : 0<(encodeNat n).length := by
  simp [encodeNat]

lemma arithmeticGate_encode_length_pos {n : ℕ} (g : ArithmeticGate n) : 0<g.encode.length := by
  cases g <;> simp [ArithmeticGate.encode,encodeNat]

lemma gates_length_le_flatMap_encode {n : ℕ} (gs : List (ArithmeticGate n)) :
    gs.length≤(gs.flatMap ArithmeticGate.encode).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg:=arithmeticGate_encode_length_pos g
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

lemma circuit_gates_length_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.gates.length≤C.encode.length := by
  have hh:=gates_length_le_flatMap_encode C.gates
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma output_count_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.outputs.length≤C.encode.length := by
  have hh : C.outputs.length≤(C.outputs.flatMap encodeNat).length := by
    induction C.outputs with
    | nil => rfl
    | cons o os ih =>
      have ho:=encodeNat_length_pos o
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma ReducedCircuit.dimension_le_encode (I : ReducedCircuit) : I.n+1≤I.C.encode.length := by
  rw [←I.outputCount]
  exact output_count_le_encode I.C

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_common_degree_sample_metadata_proof :
    ∃ (n bound : Word → ℕ) (degree : Word × ℕ → ℕ),
      ComputableTidilyInPolyTime n encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit r) (xs : List ℤ),
        ValidCircuit .rational C →
        let x := C.encode++encodeList encodeInt xs
        n x = r ∧ bound x = 2^(C.gates.length+1) ∧
        (∀ i, i < r+(r+1) → degree (x,i) = 2^(C.gates.length+1)) ∧
        degree (x,r+(r+1)) = 2 := by
  obtain ⟨data,hData,hDataValue⟩ := native_sampled_circuit_input_data
  obtain ⟨D,O,B,hD,hO,hB,hBValue,hDegrees⟩ := circuit_formal_degree_metadata
  let raw : Word → RawCircuit := fun w => (data w).1.1
  have hRaw : ComputableTidilyInPolyTime raw encBits encRawCircuit := hData.fst'.fst'
  let n : Word → ℕ := fun w => (raw w).1
  let bound : Word → ℕ := fun w => B (raw w)
  let degree : Word × ℕ → ℕ := fun q =>
    if q.2 < n q.1+(n q.1+1) then bound q.1 else 2
  have hn : ComputableTidilyInPolyTime n encBits encNat := hRaw.fst'
  have hBound : ComputableTidilyInPolyTime bound encBits encNat := hB.comp hRaw
  have hx := fst encBits encNat
  have hi := snd encBits encNat
  have hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat :=
    ite_decide (binary_lt' hi (binary_add' (hn.comp hx) (binary_add' (hn.comp hx) (const 1))))
      (hBound.comp hx) (const 2)
  refine ⟨n,bound,degree,hn,hBound,hDegree,?_⟩
  intro r C xs hValid
  dsimp only
  let x := C.encode++encodeList encodeInt xs
  have hRawValue : raw x = C.raw :=
    congrArg (fun z : (RawCircuit × Word) × List (Bool × ℕ) => z.1.1)
      (hDataValue r C xs hValid)
  have hnValue : n x = r := by
    change (raw x).1 = r
    rw [hRawValue]
    rfl
  have hBoundValue : bound x = 2^(C.gates.length+1) := by
    change B (raw x) = _
    rw [hRawValue,hBValue]
    simp only [ArithmeticCircuit.raw,List.length_map]
  refine ⟨hnValue,hBoundValue,?_,?_⟩
  · intro i hi
    change (if i < n x+(n x+1) then bound x else 2) = _
    rw [hnValue,hBoundValue,if_pos hi]
  · change (if r+(r+1) < n x+(n x+1) then bound x else 2) = 2
    rw [hnValue,if_neg (lt_irrefl _)]
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_general_sampled_scalar_data :
    ∃ scalar : Word × ℕ → Bool × ℕ,
      ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (j : ℕ),
        ValidCircuit .rational C →
        scalar (C.encode++encodeList encodeInt xs,j) =
          (decide (((xs[j]?).getD 0)<0),((xs[j]?).getD 0).natAbs) := by
  obtain ⟨data,hData,hValue⟩ := native_sampled_circuit_input_data
  let scalar : Word × ℕ → Bool × ℕ := fun q => ((data q.1).2[q.2]?).getD (false,0)
  have hScalar : ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) :=
    listGetD_binary (encA:=encPair encBool encNat) (false,0)
      (hData.comp (fst encBits encNat)).snd' (snd encBits encNat)
  refine ⟨scalar,hScalar,?_⟩
  intro n C xs j hValid
  dsimp only [scalar]
  rw [hValue n C xs hValid]
  simp only [List.getElem?_map]
  cases h : xs[j]? <;> simp [h]
end APSCounting893.Main
end Component_18

section Component_19

set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def generatorSampleWord {n : ℕ} (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ) : Word :=
  frame (C.encode++encodeList encodeInt xs)++b.bits
def generatorSampleBlock (x : Word) : ℕ := ofBits (dropFrame x)
lemma native_generator_sample_block : ComputableTidilyInPolyTime generatorSampleBlock encBits encNat :=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
lemma generator_sample_word_block {n : ℕ} (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ) :
    generatorSampleBlock (generatorSampleWord C xs b) = b := by
  simp only [generatorSampleBlock,generatorSampleWord,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
lemma native_generator_sample_input_data :
    ∃ (n bound : Word → ℕ) (scalar : Word × ℕ → Bool × ℕ),
      ComputableTidilyInPolyTime n encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit r) (xs : List ℤ) (b : ℕ),
        ValidCircuit .rational C →
        n (generatorSampleWord C xs b) = r ∧
        bound (generatorSampleWord C xs b) = 2^(C.gates.length+1) ∧
        ∀ j : ℕ,scalar (generatorSampleWord C xs b,j) =
          (decide (((xs[j]?).getD 0)<0),((xs[j]?).getD 0).natAbs) := by
  obtain ⟨n,bound,degree,hn,hBound,hDegree,hValue⟩ := native_common_degree_sample_metadata_proof
  obtain ⟨scalar,hScalar,hScalarValue⟩ := native_general_sampled_scalar_data
  refine ⟨n ∘ unframe,bound ∘ unframe,(fun q => scalar (unframe q.1,q.2)),
    hn.comp ComputableTidilyInPolyTime.unframe,hBound.comp ComputableTidilyInPolyTime.unframe,
    hScalar.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod (snd encBits encNat)),?_⟩
  intro r C xs b hValid
  simp only [Function.comp_apply,generatorSampleWord,unframe_frame_append]
  obtain ⟨hN,hD,hRest⟩ := hValue r C xs hValid
  exact ⟨hN,hD,fun j => hScalarValue r C xs j hValid⟩
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_binaryListProduct :
    ComputableTidilyInPolyTime (List.prod : List ℕ → ℕ) (encList encNat) encNat := by
  have hq:=fst (encPair (encList encNat) encNat) encNat
  have h:=foldlWith_of_bounded_growth (encA:=encNat) (encL:=encList encNat)
    (encB:=encNat) (par:=fun l : List ℕ=>l) (list:=fun l=>l)
    (step:=fun _ s a=>s*a) id' id' (const 1)
    (binary_mul.comp (hq.snd'.prod (snd _ _)))
    (growth:=fun l=>(encList encNat l).length+1) (.add .self (.const 1))
    (fun l s a ha=>by
      have hh:=length_le_encList_of_mem encNat ha
      simp only [encNat_apply,Nat.size_eq_bits_len] at hh ⊢
      have hm:=Nat.size_mul_le s a
      omega)
  simpa only [←List.prod_eq_foldl] using h
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).sum
lemma native_bounded_sum_range :
    ComputableTidilyInPolyTime List.range encUnary (encList encNat) := by
  have h:=(map unary_to_binary).comp range
  apply h.of_enc_eq
  intro n
  congr 1
  exact (List.map_id (List.range n)).symm
lemma native_boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinarySum n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact binary_sum.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma boundedBinarySum_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinarySum n term x=∑ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinarySum
  rw [min_eq_left hn]
  have h (m : ℕ) : ((List.range m).map (fun i=>term (x,i))).sum=
      ∑ i∈Finset.range m,term (x,i) := by
    induction m with
    | zero=>simp
    | succ m hm=>
      simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
        List.sum_nil,add_zero,Finset.sum_range_succ,hm]
  rw [h]
  exact (Fin.sum_univ_eq_sum_range (fun i=>term (x,i)) (n x)).symm
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinaryProduct (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).prod
lemma native_boundedBinaryProduct (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinaryProduct n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact native_binaryListProduct.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma list_range_map_prod_fin (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).prod=∏ i : Fin n,f i.val := by
  rw [Fin.prod_univ_eq_prod_range]
  induction n with
  | zero=>simp
  | succ n hn=>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one,Finset.prod_range_succ,hn]
lemma boundedBinaryProduct_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinaryProduct n term x=∏ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinaryProduct
  rw [min_eq_left hn,list_range_map_prod_fin]
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def degreeMetadataIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_degreeMetadataIndexWord :
    ComputableTidilyInPolyTime degreeMetadataIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
def degreePrefixProduct (degree : Word × ℕ → ℕ) (q : Word × ℕ) : ℕ :=
  boundedBinaryProduct (fun w=>ofBits (dropFrame w))
    (fun p=>degree (unframe p.1,p.2)) (degreeMetadataIndexWord q)
def degreePrefixSum (degree : Word × ℕ → ℕ) (q : Word × ℕ) : ℕ :=
  boundedBinarySum (fun w=>ofBits (dropFrame w))
    (fun p=>degree (unframe p.1,p.2)) (degreeMetadataIndexWord q)
lemma native_degreePrefixProduct (degree : Word × ℕ → ℕ)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (degreePrefixProduct degree) (encPair encBits encNat) encNat :=
  (native_boundedBinaryProduct _ _ (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
    (hd.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod
      (snd encBits encNat)))).comp native_degreeMetadataIndexWord
lemma native_degreePrefixSum (degree : Word × ℕ → ℕ)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (degreePrefixSum degree) (encPair encBits encNat) encNat :=
  (native_boundedBinarySum _ _ (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
    (hd.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod
      (snd encBits encNat)))).comp native_degreeMetadataIndexWord
def omittedDegreeProduct (n : Word → ℕ) (degree : Word × ℕ → ℕ) (w : Word) : ℕ :=
  boundedBinaryProduct (fun u=>n (unframe u))
    (fun q=>if q.2=ofBits (dropFrame q.1) then 1 else degree (unframe q.1,q.2)) w
lemma native_omittedDegreeProduct (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (omittedDegreeProduct n degree) encBits encNat := by
  have hx:=fst encBits encNat
  have hi:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hx)
  have hValue:=hd.comp ((ComputableTidilyInPolyTime.unframe.comp hx).prod (snd encBits encNat))
  exact native_boundedBinaryProduct _ _ (hn.comp ComputableTidilyInPolyTime.unframe)
    (ite_decide (decide_eq' (snd encBits encNat) hi) (const 1) hValue)
def resultantDegreeMetadata (n : Word → ℕ) (degree : Word × ℕ → ℕ) (x : Word) : ℕ :=
  boundedBinarySum n (fun q=>omittedDegreeProduct n degree (degreeMetadataIndexWord q)) x
lemma native_resultantDegreeMetadata (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (resultantDegreeMetadata n degree) encBits encNat :=
  native_boundedBinarySum _ _ hn ((native_omittedDegreeProduct n degree hn hd).comp native_degreeMetadataIndexWord)
lemma degreePrefixProduct_correct (degree : Word × ℕ → ℕ) (x : Word) (k : ℕ)
    (hk : k ≤ x.length) :
    degreePrefixProduct degree (x,k)=∏ i : Fin k,degree (x,i.val) := by
  have hLen : k ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [degreePrefixProduct,boundedBinaryProduct,degreeMetadataIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,list_range_map_prod_fin]
lemma degree_sum_range_fin (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum=∑ i : Fin n,f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero=>simp
  | succ n hn=>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
      List.sum_nil,add_zero,Finset.sum_range_succ,hn]
lemma degreePrefixSum_correct (degree : Word × ℕ → ℕ) (x : Word) (k : ℕ)
    (hk : k ≤ x.length) :
    degreePrefixSum degree (x,k)=∑ i : Fin k,degree (x,i.val) := by
  have hLen : k ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [degreePrefixSum,boundedBinarySum,degreeMetadataIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,degree_sum_range_fin]
lemma omittedDegreeProduct_frame (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (x : Word) (k : ℕ) (hn : n x ≤ x.length) :
    omittedDegreeProduct n degree (frame x++k.bits)=
      ∏ i : Fin (n x),if i.val=k then 1 else degree (x,i.val) := by
  have hLen : n x ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [omittedDegreeProduct,boundedBinaryProduct,unframe_frame_append,
    dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,list_range_map_prod_fin]
lemma resultantDegreeMetadata_correct (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    resultantDegreeMetadata n degree x=
      ∑ i : Fin (n x),∏ k∈Finset.univ.erase i,degree (x,k.val) := by
  classical
  rw [resultantDegreeMetadata,boundedBinarySum_of_le _ _ x hn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show degreeMetadataIndexWord (x,i.val)=frame x++i.val.bits from rfl,
    omittedDegreeProduct_frame n degree x i.val hn]
  rw [←Finset.prod_erase_mul Finset.univ (fun k : Fin (n x)=>if k.val=i.val then 1 else degree (x,k.val))
    (Finset.mem_univ i)]
  simp only [ite_true,mul_one]
  apply Finset.prod_congr rfl
  intro k hk
  have hNe : k.val≠i.val := fun he=>(Finset.mem_erase.mp hk).1 (Fin.ext he)
  rw [if_neg hNe]
lemma uniform_resultant_degree_metadata_proof
    (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (P S : Word × ℕ → ℕ) (M : Word → ℕ),
      ComputableTidilyInPolyTime P (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime S (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime M encBits encNat ∧
      (∀ (x : Word) (k : ℕ),k ≤ x.length →
        P (x,k)=(∏ i : Fin k,degree (x,i.val)) ∧
        S (x,k)=(∑ i : Fin k,degree (x,i.val))) ∧
      ∀ x,n x ≤ x.length →
        M x=(∑ i : Fin (n x),∏ k∈Finset.univ.erase i,degree (x,k.val)) := by
  exact ⟨degreePrefixProduct degree,degreePrefixSum degree,resultantDegreeMetadata n degree,
    native_degreePrefixProduct degree hd,native_degreePrefixSum degree hd,
    native_resultantDegreeMetadata n degree hn hd,
    (fun x k hk=>⟨degreePrefixProduct_correct degree x k hk,degreePrefixSum_correct degree x k hk⟩),
    fun x hx=>resultantDegreeMetadata_correct n degree x hx⟩
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma generator_sample_word_lengths {n : ℕ} (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
    (hOutput : C.outputs.length=n+1) :
    n+(n+1)+1≤(generatorSampleWord C xs b).length ∧ 5≤(generatorSampleWord C xs b).length := by
  have hOut := output_count_le_encode C
  rw [hOutput] at hOut
  have hCode : 2≤C.encode.length := by
    simp only [ArithmeticCircuit.encode,encodeList,encodeNat,List.length_append,List.length_cons]
    omega
  simp only [generatorSampleWord,List.length_append,length_frame]
  omega
lemma native_generator_resultant_metadata :
    ∃ (N D B : Word → ℕ) (degree : Word × ℕ → ℕ),
      ComputableTidilyInPolyTime N encBits encNat ∧
      ComputableTidilyInPolyTime D encBits encNat ∧
      ComputableTidilyInPolyTime B encBits encNat ∧
      ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length=n+1),ValidCircuit .rational C →
        let x := generatorSampleWord C xs b
        let delta := 2^(C.gates.length+1)
        N x=n+(n+1) ∧ D x=delta ∧
        (∀ i,i<n+(n+1) → degree (x,i)=delta) ∧ degree (x,n+(n+1))=2 ∧
        N x+1≤x.length ∧ 5≤x.length ∧
        (b+(n+(n+1))+1)*(∑ i : Fin (n+(n+1)+1),
          ∏ q∈Finset.univ.erase i,Fin.lastCases 2 (fun _ : Fin (n+(n+1)) => delta) q)<B x := by
  obtain ⟨n,D,scalar,hn,hD,hScalar,hData⟩ := native_generator_sample_input_data
  let N := fun x => n x+(n x+1)
  let degree := fun q : Word×ℕ => if q.2<N q.1 then D q.1 else 2
  have hN : ComputableTidilyInPolyTime N encBits encNat :=
    binary_add' hn (binary_add' hn (const 1))
  have hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat :=
    ite_decide (binary_lt' (snd encBits encNat) (hN.comp (fst encBits encNat)))
      (hD.comp (fst encBits encNat)) (const 2)
  let NN := fun x => N x+1
  have hNN : ComputableTidilyInPolyTime NN encBits encNat := binary_add' hN (const 1)
  let H := fun x => generatorSampleBlock x+N x+1
  have hH : ComputableTidilyInPolyTime H encBits encNat :=
    binary_add' (binary_add' native_generator_sample_block hN) (const 1)
  let B := fun x => H x*resultantDegreeMetadata NN degree x+1
  have hB : ComputableTidilyInPolyTime B encBits encNat :=
    binary_add' (binary_mul' hH (native_resultantDegreeMetadata NN degree hNN hDegree)) (const 1)
  refine ⟨N,D,B,degree,hN,hD,hB,hDegree,?_⟩
  intro r C xs b hOutput hValid
  dsimp only
  let x := generatorSampleWord C xs b
  obtain ⟨hNv,hDv,hSc⟩ := hData r C xs b hValid
  have hNval : N x=r+(r+1) := by dsimp [N,x];rw [hNv]
  have hDeg (i : ℕ) (hi : i<r+(r+1)) : degree (x,i)=2^(C.gates.length+1) := by
    change (if i<N x then D x else 2)=_
    rw [hNval,if_pos hi]
    exact hDv
  have hLast : degree (x,r+(r+1))=2 := by
    change (if r+(r+1)<N x then D x else 2)=_
    rw [hNval,if_neg (lt_irrefl _)]
  obtain ⟨hLength,hFive⟩ := generator_sample_word_lengths C xs b hOutput
  have hNNlen : NN x≤x.length := by dsimp [NN];rw [hNval];exact hLength
  refine ⟨hNval,hDv,hDeg,hLast,hNNlen,hFive,?_⟩
  have hM : resultantDegreeMetadata NN degree x =
      ∑ i : Fin (r+(r+1)+1),∏ q∈Finset.univ.erase i,degree (x,q.val) := by
    exact (resultantDegreeMetadata_correct NN degree x hNNlen).trans
      (congrArg (fun k : ℕ => ∑ i : Fin k,∏ q∈Finset.univ.erase i,degree (x,q.val))
        (show NN x=r+(r+1)+1 from congrArg (fun k => k+1) hNval))
  have hDF : (fun i : Fin (r+(r+1)+1) => degree (x,i.val))=
      Fin.lastCases 2 (fun _ : Fin (r+(r+1)) => 2^(C.gates.length+1)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.val_last,Fin.lastCases_last] using hLast
    · simpa only [Fin.coe_castSucc,Fin.lastCases_castSucc] using hDeg j.val j.isLt
  have hHval : H x=b+(r+(r+1))+1 := by
    dsimp only [H]
    rw [hNval,generator_sample_word_block]
  change _<H x*resultantDegreeMetadata NN degree x+1
  rw [hHval,hM]
  have hProd : (∑ i : Fin (r+(r+1)+1),∏ q∈Finset.univ.erase i,degree (x,q.val))=
      ∑ i : Fin (r+(r+1)+1),∏ q∈Finset.univ.erase i,
        Fin.lastCases 2 (fun _ : Fin (r+(r+1)) => 2^(C.gates.length+1)) q := by
    simpa only using congrArg (fun f : Fin (r+(r+1)+1) → ℕ =>
      ∑ i : Fin (r+(r+1)+1),∏ q∈Finset.univ.erase i,f q) hDF
  rw [hProd]
  exact Nat.lt_succ_self _
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def polynomialGateValue (P : CoefficientPresentation) {n : ℕ}
    (prior : List (MvPolynomial (Fin n) P.Field)) : ArithmeticGate n → Option (MvPolynomial (Fin n) P.Field)
  | .variable i => some (MvPolynomial.X i)
  | .constant cs => some (MvPolynomial.C (P.scalar cs))
  | .add a b => do return (← prior[a]?) + (← prior[b]?)
  | .sub a b => do return (← prior[a]?) - (← prior[b]?)
  | .mul a b => do return (← prior[a]?) * (← prior[b]?)
  | .div _ _ => none

noncomputable def polynomialCircuitStep (P : CoefficientPresentation) {n : ℕ}
    (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n) :
    Option (List (MvPolynomial (Fin n) P.Field)) := do
  let prior ← acc
  let value ← polynomialGateValue P prior g
  return prior ++ [value]

noncomputable def polynomialCircuitValues (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  C.gates.foldl (polynomialCircuitStep P) (some [])

lemma polynomialGateValue_fraction {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (hg : match g with | .div _ _ => False | _ => True) :
    gateValue P (prior.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) g =
      (polynomialGateValue P prior g).map (algebraMap _ (CircuitFunctionField P n)) := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_add]
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_sub]
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_mul]
  | div a b => exact hg.elim

lemma polynomialCircuitValues_fraction {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    circuitValues P C = (polynomialCircuitValues P C).map
      (List.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) := by
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  have hstep (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n)
      (hg : match g with | .div _ _ => False | _ => True) :
      (do
        let prior ← acc.map (List.map f)
        let value ← gateValue P prior g
        pure (prior ++ [value])) = (polynomialCircuitStep P acc g).map (List.map f) := by
    cases acc with
    | none => rfl
    | some prior =>
      change (gateValue P (prior.map f) g).bind (fun value => some (prior.map f ++ [value])) = _
      rw [polynomialGateValue_fraction P prior g hg]
      cases hval : polynomialGateValue P prior g <;>
        simp [polynomialCircuitStep,hval,f]
  have hfold (gs : List (ArithmeticGate n))
      (hgs : ∀ g ∈ gs, match g with | .div _ _ => False | _ => True)
      (acc : Option (List (MvPolynomial (Fin n) P.Field))) :
      gs.foldl (fun acc g => do
        let prior ← acc
        let value ← gateValue P prior g
        pure (prior ++ [value])) (acc.map (List.map f)) =
      (gs.foldl (polynomialCircuitStep P) acc).map (List.map f) := by
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,List.foldl_cons,hstep acc g (hgs g (by simp))]
      exact ih (fun g hg => hgs g (by simp [hg])) _
  exact hfold C.gates hdf (some [])

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialGateValue_degree {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (f : MvPolynomial (Fin n) P.Field) (hf : polynomialGateValue P prior g=some f) :
    f.totalDegree ≤ gateFormalDegree (prior.map MvPolynomial.totalDegree) g := by
  cases g with
  | «variable» i =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | «constant» cs =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_add _ _
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_sub _ _
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_mul _ _
  | div a b => simp [polynomialGateValue] at hf

end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma list_getD_le_of_forall₂ {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    (xs[i]?).getD 0 ≤ (ys[i]?).getD 0 := by
  induction h generalizing i with
  | nil => simp
  | @cons a b xs ys hab htail ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

lemma gateFormalDegree_mono {n : ℕ} {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys)
    (g : ArithmeticGate n) : gateFormalDegree xs g ≤ gateFormalDegree ys g := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b | sub a b | div a b => exact max_le_max (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)
  | mul a b => exact Nat.add_le_add (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)

end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialCircuitFold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (polynomialCircuitStep P) none=none := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gs.foldl (polynomialCircuitStep P) none=none
    exact ih

lemma polynomialCircuitFold_degrees {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n))
    (prior : List (MvPolynomial (Fin n) P.Field)) (ds : List ℕ)
    (hprior : List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) ds)
    (out : List (MvPolynomial (Fin n) P.Field))
    (hout : gs.foldl (polynomialCircuitStep P) (some prior)=some out) :
    List.Forall₂ (· ≤ ·) (out.map MvPolynomial.totalDegree)
      (gs.foldl (fun ds g => ds++[gateFormalDegree ds g]) ds) := by
  induction gs generalizing prior ds with
  | nil =>
    have heq : prior=out := Option.some.inj hout
    subst out
    exact hprior
  | cons g gs ih =>
    cases hv : polynomialGateValue P prior g with
    | none =>
      have hs : polynomialCircuitStep P (some prior) g=none := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs,polynomialCircuitFold_none] at hout
      cases hout
    | some v =>
      have hs : polynomialCircuitStep P (some prior) g=some (prior++[v]) := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs] at hout
      rw [List.foldl_cons]
      apply ih (prior++[v]) (ds++[gateFormalDegree ds g]) ?_ hout
      rw [List.map_append]
      apply List.rel_append hprior
      exact .cons ((polynomialGateValue_degree P prior g v hv).trans (gateFormalDegree_mono hprior g)) .nil

lemma polynomialCircuitValues_degrees {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (prior : List (MvPolynomial (Fin n) P.Field)) (hp : polynomialCircuitValues P C=some prior) :
    List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) (formalDegrees C) :=
  polynomialCircuitFold_degrees P C.gates [] [] .nil prior hp

end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_eq_of_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (prior : List (MvPolynomial (Fin n) P.Field))
    (hv : circuitValues P C = some (prior.map (algebraMap _ (CircuitFunctionField P n))))
    (j : Fin C.outputs.length) : circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  classical
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  let v := ((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  let p := (prior[C.outputs[j]]?).getD 0
  have hp : f p=v := by
    dsimp only [v,p]
    rw [hv]
    simp only [Option.getD_some,List.getElem?_map]
    cases hh : prior[C.outputs[j]]? <;> simp [f,hh]
  have hex : ∃ p : MvPolynomial (Fin n) P.Field, f p=v := ⟨p,hp⟩
  have hchosen : f (circuitPolynomials P C j)=v := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact (IsFractionRing.injective _ _) (hchosen.trans hp.symm)

lemma polynomialCircuitValues_exists_of_valid_divisionFree {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    ∃ prior : List (MvPolynomial (Fin n) P.Field), polynomialCircuitValues P C=some prior ∧
      ∀ j : Fin C.outputs.length, circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  have hv:=polynomialCircuitValues_fraction P C hdf
  obtain ⟨values,hvalues,_⟩:=hvalid.2
  cases hp : polynomialCircuitValues P C with
  | none => rw [hp,Option.map_none,hvalues] at hv;cases hv
  | some prior =>
    refine ⟨prior,rfl,?_⟩
    have heq : circuitValues P C=some (prior.map (algebraMap _ (CircuitFunctionField P n))) := by
      simpa only [hp,Option.map_some] using hv
    exact circuitPolynomials_eq_of_polynomial_values P C prior heq

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma coefficientMap_totalDegree_le {K L σ : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma divisionFree_circuitPolynomials_totalDegree_le {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) : (circuitPolynomials P C j).totalDegree≤outputFormalDegree C j := by
  obtain ⟨prior,hp,hchosen⟩:=polynomialCircuitValues_exists_of_valid_divisionFree P C hvalid hdf
  rw [hchosen j]
  have hh:=list_getD_le_of_forall₂ (polynomialCircuitValues_degrees P C prior hp) C.outputs[j]
  change _≤((formalDegrees C)[C.outputs[j]]?).getD 0
  cases ha : prior[C.outputs[j]]? <;>
    simpa only [List.getElem?_map,ha,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,MvPolynomial.totalDegree_zero] using hh

lemma ReducedCircuit.output_degree_le (I : ReducedCircuit) (j : Fin (I.n+1)) :
    (I.rawMap.F j).totalDegree ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j)) := by
  have hh:=divisionFree_circuitPolynomials_totalDegree_le .rational I.C I.valid I.divisionFree (Fin.cast I.outputCount.symm j)
  have hm := (coefficientMap_totalDegree_le (algebraMap ℚ ℂ) (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))).trans hh
  change _ ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j))
  exact hm.trans (le_max_right _ _)

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma natList_getD_bound (xs : List ℕ) (M : ℕ) (h : ∀ d ∈ xs,d≤M) (i : ℕ) : (xs[i]?).getD 0≤M := by
  cases hi : xs[i]? with
  | none => simp [hi]
  | some v => simpa only [hi,Option.getD_some] using h v (List.mem_of_getElem? hi)

lemma gateFormalDegree_le_double {n : ℕ} (xs : List ℕ) (M : ℕ) (hM : 1≤M)
    (h : ∀ d ∈ xs,d≤M) (g : ArithmeticGate n) : gateFormalDegree xs g≤2*M := by
  cases g with
  | «variable» i => change 1≤2*M;omega
  | «constant» cs => exact Nat.zero_le _
  | add a b | sub a b | div a b =>
    exact (max_le (natList_getD_bound xs M h a) (natList_getD_bound xs M h b)).trans (by omega)
  | mul a b =>
    have ha:=natList_getD_bound xs M h a
    have hb:=natList_getD_bound xs M h b
    change (xs[a]?).getD 0+(xs[b]?).getD 0≤2*M
    omega

lemma formalDegree_fold_bound {n : ℕ} (gs : List (ArithmeticGate n)) (xs : List ℕ) (M : ℕ)
    (hM : 1≤M) (h : ∀ d ∈ xs,d≤M) :
    ∀ d ∈ gs.foldl (fun xs g => xs++[gateFormalDegree xs g]) xs,d≤2^gs.length*M := by
  induction gs generalizing xs M with
  | nil => simpa using h
  | cons g gs ih =>
    have hnew : ∀ d ∈ xs++[gateFormalDegree xs g],d≤2*M := by
      intro d hd
      rcases List.mem_append.mp hd with hd|hd
      · exact (h d hd).trans (by omega)
      · have heq : d=gateFormalDegree xs g := by simpa using hd
        rw [heq]
        exact gateFormalDegree_le_double xs M hM h g
    intro d hd
    have hh:=ih (xs++[gateFormalDegree xs g]) (2*M) (by omega) hnew d hd
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

lemma formalDegrees_entry_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (i : ℕ) :
    ((formalDegrees C)[i]?).getD 0≤2^C.gates.length := by
  apply natList_getD_bound
  simpa only [formalDegrees,mul_one] using formalDegree_fold_bound C.gates [] 1 le_rfl (by simp)

lemma outputFormalDegree_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (j : Fin C.outputs.length) :
    outputFormalDegree C j≤2^C.gates.length := formalDegrees_entry_le_exponential C C.outputs[j]

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma generator_integer_lift_degree {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) (F : MvPolynomial (Fin n) ℤ)
    (hF : MvPolynomial.map (Int.castRingHom ℚ) F=circuitPolynomials .rational C j) :
    F.totalDegree≤2^(C.gates.length+1) := by
  have hBound := (divisionFree_circuitPolynomials_totalDegree_le .rational C hValid hNoDiv j).trans
    (outputFormalDegree_le_exponential C j)
  change (circuitPolynomials .rational C j : MvPolynomial (Fin n) ℚ).totalDegree≤2^C.gates.length at hBound
  have hBound' : F.totalDegree≤2^C.gates.length := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro e he
    have hNe : (circuitPolynomials .rational C j : MvPolynomial (Fin n) ℚ).coeff e≠0 := by
      have hEq := congrArg (fun q : MvPolynomial (Fin n) ℚ => q.coeff e) hF
      have hMapNe : (MvPolynomial.map (Int.castRingHom ℚ) F).coeff e≠0 := by
        rw [MvPolynomial.coeff_map]
        exact (map_ne_zero_iff (Int.castRingHom ℚ) Int.cast_injective).mpr
          (MvPolynomial.mem_support_iff.mp he)
      intro hz
      exact hMapNe (hEq.trans hz)
    exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hNe)).trans hBound
  exact hBound'.trans (Nat.pow_le_pow_right (by omega) (by omega))
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Turing.MultiTapeTM
lemma generator_sampled_resultant_coefficient_zero_in_ch_proof :
    ∃ (B : Word → ℕ) (L : Language),
      ComputableTidilyInPolyTime B encBits encNat ∧ InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        let x := frame (C.encode++encodeList encodeInt xs)++b.bits
        let delta := 2^(C.gates.length+1)
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),
            f.Monic → 0<f.natDegree →
            let rho : Polynomial ℤ →+* AdjoinRoot f :=
              (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
            let params := fun j => rho (sampleBasisPolynomial ℤ xs b j)
            let R := auxiliaryResultant (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
              (fun j : Fin n => params j.val) (fun j : Fin n => params (n+j.val))
              (fun j : Fin (n+1) => params (n+n+j.val)) (fun _ => delta)
            ∀ t : ℕ,
              L (pairWord (frame x++t.bits) (encodeNat p++encodeList encodeNat
                ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
                R.coeff (Finsupp.equivFunOnFinite.symm
                  (fun i : Fin 4 => t/(B x)^i.val%B x))=0 := by
  obtain ⟨N,D,B,degree,hN,hD,hB,hDegree,hData⟩ := native_generator_resultant_metadata
  obtain ⟨L,hL,hTest⟩ := generator_sampled_resultant_coefficient_language_proof N D B degree hN hD hB hDegree
  refine ⟨B,L,hB,hL,?_⟩
  intro n C xs b hOutput hValid hNoDiv
  dsimp only
  intro F hFQ p hp f hf hfDeg
  obtain ⟨hNv,hDv,hDeg,hLast,hLength,hFive,hBound⟩ := hData n C xs b hOutput hValid
  have hFD (j : Fin (n+1)) : (F j).totalDegree≤2^(C.gates.length+1) :=
    generator_integer_lift_degree C hValid hNoDiv (Fin.cast hOutput.symm j) (F j) (hFQ j)
  exact hTest n C xs b hOutput hValid hNoDiv hNv hDv hDeg hLast hLength hFive hBound F hFQ hFD p hp f hf hfDeg
end APSCounting893.Main
end Component_34

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    ∃ (B : Word → ℕ) (L : Language),
      ComputableTidilyInPolyTime B encBits encNat ∧ InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        let x := frame (C.encode++encodeList encodeInt xs)++b.bits
        let delta := 2^(C.gates.length+1)
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),
            f.Monic → 0<f.natDegree →
            let rho : Polynomial ℤ →+* AdjoinRoot f :=
              (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
            let params := fun j => rho ((@Polynomial.ofFn ℤ _ (fun a b => Classical.propDecidable (a=b)) b (fun r : Fin b => (xs[j*b+r.val]?).getD 0)))
            let R := auxiliaryResultant (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
              (fun j : Fin n => params j.val) (fun j : Fin n => params (n+j.val))
              (fun j : Fin (n+1) => params (n+n+j.val)) (fun _ => delta)
            ∀ t : ℕ,
              L (pairWord (frame x++t.bits) (encodeNat p++encodeList encodeNat
                ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
                R.coeff (Finsupp.equivFunOnFinite.symm
                  (fun i : Fin 4 => t/(B x)^i.val%B x))=0 := by
  exact generator_sampled_resultant_coefficient_zero_in_ch_proof

