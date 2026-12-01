-- Prove2me | solution 1 for APSCounting893.Main.auxiliary_resultant_nonzero_any_field
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:44:01.957464+00:00
-- url     : https://prove2.me/submissions/83965c9b-02ad-4b54-8121-784a350e0a48

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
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
end APSCounting893.Main
end Component_1

section Component_2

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
end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma field_map_constant_specialization {K : Type} [CommRing K] {σ : Type}
    (s : K) (p : MvPolynomial σ K) :
    MvPolynomial.map (Polynomial.evalRingHom s) (MvPolynomial.map Polynomial.C p) = p := by
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_map,MvPolynomial.coeff_map]
  exact Polynomial.eval_C

lemma field_resultant_partial_perturbation_ne_zero {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i, 0 < d i)
    (G M : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i, (G i).IsHomogeneous (d i))
    (hM : ∀ i, (M i).IsHomogeneous (d i))
    (active : Fin (n+1) → Bool)
    (hbase : homogeneousResultant d (fun i => if active i then M i else G i) ≠ 0) :
    homogeneousResultant d (fun i =>
      if active i then MvPolynomial.map Polynomial.C (G i) +
        MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (M i)
      else MvPolynomial.map Polynomial.C (G i)) ≠ (0 : Polynomial K) := by
  classical
  let A : Fin (n+1) → MvPolynomial (Fin (n+1)) (Polynomial K) := fun i =>
    if active i then MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (G i) +
      MvPolynomial.map Polynomial.C (M i)
    else MvPolynomial.map Polynomial.C (G i)
  let P : Polynomial K := homogeneousResultant d A
  have hP0 : P.eval 0 ≠ 0 := by
    change (Polynomial.evalRingHom 0) (homogeneousResultant d A) ≠ 0
    rw [resultant_map_any_ring]
    have hA : (fun i => MvPolynomial.map (Polynomial.evalRingHom (0 : K)) (A i)) =
        (fun i => if active i then M i else G i) := by
      funext i
      cases h : active i <;> simp [A,h,field_map_constant_specialization]
    rw [hA]
    exact hbase
  obtain ⟨s,hs,hPs⟩ : ∃ s : K, s ≠ 0 ∧ P.eval s ≠ 0 := by
    by_contra h
    push Not at h
    have hz := polynomial_zero_of_eval_zero_off_zero P h
    exact hP0 (by rw [hz,Polynomial.eval_zero])
  have hPspec : P.eval s = homogeneousResultant d (fun i =>
      if active i then MvPolynomial.C s * G i + M i else G i) := by
    change (Polynomial.evalRingHom s) (homogeneousResultant d A) = _
    rw [resultant_map_any_ring]
    apply congrArg (homogeneousResultant d)
    funext i
    cases h : active i <;> simp [A,h,field_map_constant_specialization]
  intro hzero
  have hres : homogeneousResultant d (fun i =>
      if active i then G i + MvPolynomial.C s⁻¹ * M i else G i) = 0 := by
    have he := congrArg (Polynomial.evalRingHom s⁻¹) hzero
    rw [map_zero,resultant_map_any_ring] at he
    have hB : (fun i => MvPolynomial.map (Polynomial.evalRingHom s⁻¹)
        (if active i then MvPolynomial.map Polynomial.C (G i) +
          MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (M i)
         else MvPolynomial.map Polynomial.C (G i))) =
        (fun i => if active i then G i + MvPolynomial.C s⁻¹ * M i else G i) := by
      funext i
      cases h : active i <;> simp [h,field_map_constant_specialization]
    rw [hB] at he
    exact he
  have hhom (i : Fin (n+1)) :
      (if active i then G i + MvPolynomial.C s⁻¹ * M i else G i).IsHomogeneous (d i) := by
    cases h : active i
    · simpa only [h,Bool.false_eq_true,if_false] using hG i
    · simp only [h,if_true]
      apply (hG i).add
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin (n+1)) s⁻¹).mul (hM i)
  obtain ⟨x,hx,hroots⟩ := (homogeneous_resultant_zero_iff_any_characteristic d hd _ hhom).mp hres
  have hsroots (i : Fin (n+1)) : MvPolynomial.eval x
      (if active i then MvPolynomial.C s * G i + M i else G i) = 0 := by
    have hh := hroots i
    cases h : active i
    · simpa only [h,Bool.false_eq_true,if_false] using hh
    · simp only [h,if_true] at hh ⊢
      have hmul := congrArg (fun z : K => s*z) hh
      simp only [map_add,map_mul,MvPolynomial.eval_C,mul_zero,mul_add] at hmul ⊢
      simpa only [← mul_assoc,mul_inv_cancel₀ hs,one_mul] using hmul
  have hhom' (i : Fin (n+1)) :
      (if active i then MvPolynomial.C s * G i + M i else G i).IsHomogeneous (d i) := by
    cases h : active i
    · simpa only [h,Bool.false_eq_true,if_false] using hG i
    · simp only [h,if_true]
      apply MvPolynomial.IsHomogeneous.add _ (hM i)
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin (n+1)) s).mul (hG i)
  apply hPs
  rw [hPspec]
  exact (homogeneous_resultant_zero_iff_any_characteristic d hd _ hhom').mpr ⟨x,hx,hsroots⟩

end APSCounting893.Main
end Component_3

section Component_4

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma field_coordinate_partial_perturbation_ne_zero {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i)
    (D : ℕ) (hD : 0 < D)
    (G : Fin n → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i, (G i).IsHomogeneous (d i))
    (H : MvPolynomial (Fin (n+1)) K) (hH : H.IsHomogeneous D)
    (haxis : ∀ x : Fin (n+1) → K, (∀ j : Fin n, x j.succ = 0) →
      MvPolynomial.eval x H = x 0 ^ D) :
    homogeneousResultant (Fin.lastCases D d)
      (Fin.lastCases (MvPolynomial.map Polynomial.C H)
        (fun i => MvPolynomial.map Polynomial.C (G i) +
          MvPolynomial.C Polynomial.X * MvPolynomial.X i.succ ^ d i)) ≠
        (0 : Polynomial K) := by
  classical
  let degrees : Fin (n+1) → ℕ := Fin.lastCases D d
  let forms : Fin (n+1) → MvPolynomial (Fin (n+1)) K := Fin.lastCases H G
  let monomials : Fin (n+1) → MvPolynomial (Fin (n+1)) K :=
    Fin.lastCases 0 (fun j => MvPolynomial.X j.succ ^ d j)
  let active : Fin (n+1) → Bool := Fin.lastCases false (fun _ => true)
  have hdeg (i : Fin (n+1)) : 0 < degrees i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [degrees,Fin.lastCases_last] using hD
    · simpa only [degrees,Fin.lastCases_castSucc] using hd j
  have hforms (i : Fin (n+1)) : (forms i).IsHomogeneous (degrees i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [forms,degrees,Fin.lastCases_last] using hH
    · simpa only [forms,degrees,Fin.lastCases_castSucc] using hG j
  have hmono (i : Fin (n+1)) : (monomials i).IsHomogeneous (degrees i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [monomials,degrees,Fin.lastCases_last]
      exact MvPolynomial.isHomogeneous_zero (Fin (n+1)) K D
    · simpa only [monomials,degrees,Fin.lastCases_castSucc] using
        MvPolynomial.isHomogeneous_X_pow j.succ (d j)
  have hbase : homogeneousResultant degrees
      (fun i => if active i then monomials i else forms i) ≠ 0 := by
    intro hz
    have hhom (i : Fin (n+1)) :
        (if active i then monomials i else forms i).IsHomogeneous (degrees i) := by
      cases h : active i <;> simp only [h,Bool.false_eq_true,if_false,if_true]
      · exact hforms i
      · exact hmono i
    obtain ⟨x,hx,hroots⟩ := (homogeneous_resultant_zero_iff_any_characteristic degrees hdeg _ hhom).mp hz
    have hxs (j : Fin n) : x j.succ = 0 := by
      have hp := hroots j.castSucc
      simp only [active,monomials,Fin.lastCases_castSucc,if_true,
        map_pow,MvPolynomial.eval_X] at hp
      exact (pow_eq_zero_iff (Nat.ne_of_gt (hd j))).mp hp
    have hx0 : x 0 = 0 := by
      have hp := hroots (Fin.last n)
      simp only [active,forms,Fin.lastCases_last,Bool.false_eq_true,if_false] at hp
      rw [haxis x hxs] at hp
      exact (pow_eq_zero_iff (Nat.ne_of_gt hD)).mp hp
    apply hx
    funext j
    exact Fin.cases hx0 hxs j
  have h := field_resultant_partial_perturbation_ne_zero degrees hdeg forms monomials
    hforms hmono active hbase
  have hsame : (fun i =>
      if active i then MvPolynomial.map Polynomial.C (forms i) +
        MvPolynomial.C Polynomial.X * MvPolynomial.map Polynomial.C (monomials i)
      else MvPolynomial.map Polynomial.C (forms i)) =
      Fin.lastCases (MvPolynomial.map Polynomial.C H)
        (fun i => MvPolynomial.map Polynomial.C (G i) +
          MvPolynomial.C Polynomial.X * MvPolynomial.X i.succ ^ d i) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [active,forms]
    · simp [active,forms,monomials]
  rw [hsame] at h
  exact h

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
end Component_6

section Component_7

set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def field_auxiliaryNonzeroEvaluation {K : Type} [CommRing K] :
    MvPolynomial (Fin 4) K →+* K :=
  MvPolynomial.eval (fun v => if v = 3 then 1 else 0)

noncomputable def field_auxiliaryPerturbationEvaluation {K : Type} [CommRing K] :
    MvPolynomial (Fin 4) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun v => if v = 0 then Polynomial.X
    else if v = 3 then 1 else 0)

lemma field_auxiliary_separating_axis {K : Type} [CommRing K] {n : ℕ}
    (lambda : Fin (n+1) → K) (x : Fin (n+(n+1)+1) → K)
    (hx : ∀ j : Fin (n+(n+1)), x j.succ = 0) :
    MvPolynomial.eval x
      (MvPolynomial.map field_auxiliaryNonzeroEvaluation (auxiliaryHForm lambda)) = x 0 ^ 2 := by
  classical
  simp [auxiliaryHForm,field_auxiliaryNonzeroEvaluation,MvPolynomial.eval_map,
    hx,map_sum]

lemma field_auxiliary_constant_evaluations {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) :
    field_auxiliaryPerturbationEvaluation.comp
      (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K) = Polynomial.C ∧
    MvPolynomial.map field_auxiliaryPerturbationEvaluation (auxiliaryEquation F c alpha i) =
      MvPolynomial.map Polynomial.C
        (MvPolynomial.map field_auxiliaryNonzeroEvaluation (auxiliaryEquation F c alpha i)) := by
  classical
  have hC : field_auxiliaryPerturbationEvaluation.comp
      (MvPolynomial.C : K →+* MvPolynomial (Fin 4) K) = Polynomial.C := by
    ext z
    simp [field_auxiliaryPerturbationEvaluation]
  refine ⟨hC,?_⟩
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,
      MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun f => MvPolynomial.map f (F j))
    ext z
    simp [field_auxiliaryPerturbationEvaluation,field_auxiliaryNonzeroEvaluation]
  · simp [Fin.addCases_right,field_auxiliaryPerturbationEvaluation,
      field_auxiliaryNonzeroEvaluation]

lemma field_auxiliary_H_evaluations {K : Type} [CommRing K] {n : ℕ}
    (lambda : Fin (n+1) → K) :
    MvPolynomial.map field_auxiliaryPerturbationEvaluation (auxiliaryHForm lambda) =
      MvPolynomial.map Polynomial.C
        (MvPolynomial.map field_auxiliaryNonzeroEvaluation (auxiliaryHForm lambda)) := by
  classical
  simp [auxiliaryHForm,field_auxiliaryPerturbationEvaluation,
    field_auxiliaryNonzeroEvaluation,map_sum]

lemma field_auxiliary_resultant_nonzero_proof {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lambda : Fin (n+1) → K) (degrees : Fin (n+(n+1)) → ℕ)
    (hdegrees : ∀ i, 0 < degrees i ∧
      (auxiliaryEquation F c alpha i).totalDegree ≤ degrees i) :
    auxiliaryResultant F c alpha lambda degrees ≠ 0 := by
  classical
  let G : Fin (n+(n+1)) → MvPolynomial (Fin (n+(n+1)+1)) K := fun i =>
    MvPolynomial.map field_auxiliaryNonzeroEvaluation
      (homogenizeAll (degrees i) (auxiliaryEquation F c alpha i))
  let H : MvPolynomial (Fin (n+(n+1)+1)) K :=
    MvPolynomial.map field_auxiliaryNonzeroEvaluation (auxiliaryHForm lambda)
  have hG (i : Fin (n+(n+1))) : (G i).IsHomogeneous (degrees i) :=
    (field_auxiliary_homogenize_homogeneous _ _ (hdegrees i).2).map _
  have hH : H.IsHomogeneous 2 := (field_auxiliary_separating_homogeneous lambda).map _
  have hnonzero := field_coordinate_partial_perturbation_ne_zero degrees
    (fun i => (hdegrees i).1) 2 (by omega) G hG H hH
    (field_auxiliary_separating_axis lambda)
  intro hz
  apply hnonzero
  have he := congrArg field_auxiliaryPerturbationEvaluation hz
  rw [map_zero] at he
  unfold auxiliaryResultant at he
  rw [resultant_map_any_ring] at he
  convert he using 1
  apply congrArg (homogeneousResultant (Fin.lastCases 2 degrees))
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,H,field_auxiliary_H_evaluations]
  · simp only [Fin.lastCases_castSucc,auxiliaryPerturbedEquation,map_add,
      map_mul,MvPolynomial.map_C,map_pow,MvPolynomial.map_X]
    have hhom :
        MvPolynomial.map field_auxiliaryPerturbationEvaluation
          (homogenizeAll (degrees j) (auxiliaryEquation F c alpha j)) =
        MvPolynomial.map Polynomial.C (G j) := by
      simp only [G,homogenizeAll_coefficient_map]
      rw [(field_auxiliary_constant_evaluations F c alpha j).2]
    rw [hhom]
    simp [field_auxiliaryPerturbationEvaluation]

end APSCounting893.Main
end Component_7

section Component_8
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
end Component_8

section Component_9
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
end Component_9

section Component_10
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

end APSCounting893.Main.FieldGeometry
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliary_resultant_nonzero_any_field_proof
    (K : Type) [Field K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lam : Fin (n+1) → K) (d : Fin (n+(n+1)) → ℕ)
    (hd : ∀ i, 0 < d i ∧ (auxiliaryEquation F c alpha i).totalDegree ≤ d i) :
    auxiliaryResultant F c alpha lam d ≠ 0 := by
  let phi : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hDegree : ∀ i, 0 < d i ∧
      (auxiliaryEquation (fun j => MvPolynomial.map phi (F j))
        (fun j => phi (c j)) (fun j => phi (alpha j)) i).totalDegree ≤ d i := by
    intro i
    refine ⟨(hd i).1, ?_⟩
    rw [← auxiliaryEquation_map phi]
    exact (FieldGeometry.coefficient_map_totalDegree_le (MvPolynomial.map phi)
      (auxiliaryEquation F c alpha i)).trans (hd i).2
  intro hz
  apply field_auxiliary_resultant_nonzero_proof
    (fun j => MvPolynomial.map phi (F j)) (fun j => phi (c j))
    (fun j => phi (alpha j)) (fun j => phi (lam j)) d hDegree
  rw [← auxiliaryResultant_map phi, hz, map_zero]
end APSCounting893.Main
end Component_11

open APSCounting893.Main
open MvPolynomial
theorem solution
    (K : Type) [Field K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lam : Fin (n+1) → K) (d : Fin (n+(n+1)) → ℕ)
    (hd : ∀ i, 0 < d i ∧ (auxiliaryEquation F c alpha i).totalDegree ≤ d i) :
    auxiliaryResultant F c alpha lam d ≠ 0 := by
  exact auxiliary_resultant_nonzero_any_field_proof K F c alpha lam d hd

