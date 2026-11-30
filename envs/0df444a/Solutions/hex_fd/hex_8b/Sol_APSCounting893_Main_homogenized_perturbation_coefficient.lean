-- Prove2me | solution 1 for APSCounting893.Main.homogenized_perturbation_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:28.252956+00:00
-- url     : https://prove2.me/submissions/6e6ac5ec-33f9-4df1-82e1-1e2c0ae2f71a

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma homogenizedExponent_succ {n : ℕ} (d : ℕ) (e : Fin n →₀ ℕ) (i : Fin n) :
    ((Finsupp.single 0 (d-e.sum (fun _ k=>k))+e.mapDomain Fin.succ) : Fin (n+1) →₀ ℕ) i.succ=e i := by
  classical
  rw [Finsupp.add_apply,Finsupp.single_apply]
  rw [if_neg (Ne.symm (Fin.succ_ne_zero i)),zero_add]
  exact Finsupp.mapDomain_apply (Fin.succ_injective n) e i
lemma homogenizedExponent_injective {n : ℕ} (d : ℕ) :
    Function.Injective (fun e : Fin n →₀ ℕ=>
      Finsupp.single 0 (d-e.sum (fun _ k=>k))+e.mapDomain Fin.succ) := by
  intro e f h
  apply Finsupp.ext
  intro i
  have hh:=congrArg (fun a : Fin (n+1) →₀ ℕ=>a i.succ) h
  simpa only [homogenizedExponent_succ] using hh
lemma homogenizeAll_coefficient_recovery {K : Type} [CommRing K] {n : ℕ}
    (d : ℕ) (p : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    (homogenizeAll d p).coeff
      (Finsupp.single 0 (d-e.sum (fun _ k=>k))+e.mapDomain Fin.succ)=p.coeff e := by
  classical
  unfold homogenizeAll
  rw [MvPolynomial.coeff_sum]
  calc
    _ = (MvPolynomial.monomial (Finsupp.single 0 (d-e.sum (fun _ k=>k))+e.mapDomain Fin.succ) (p.coeff e)).coeff
        (Finsupp.single 0 (d-e.sum (fun _ k=>k))+e.mapDomain Fin.succ) := by
      apply Finset.sum_eq_single e
      · intro f hf hfe
        rw [MvPolynomial.coeff_monomial]
        have hh : Finsupp.single 0 (d-f.sum (fun _ k=>k))+f.mapDomain Fin.succ≠
            Finsupp.single 0 (d-e.sum (fun _ k=>k))+e.mapDomain Fin.succ := by
          exact fun h=>hfe (homogenizedExponent_injective d h)
        simp only [hh,ite_false]
      · intro hnot
        rw [MvPolynomial.coeff_monomial]
        simp only [ite_true]
        exact not_not.mp (fun hz=>hnot (MvPolynomial.mem_support_iff.mpr hz))
    _ = _ := by simp
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma homogenizeAll_arbitrary_coefficient {K : Type} [CommRing K] {n : ℕ}
    (d : ℕ) (p : MvPolynomial (Fin n) K) (a : Fin (n+1) →₀ ℕ) (e : Fin n →₀ ℕ)
    (he : ∀ i,e i=a i.succ) :
    (homogenizeAll d p).coeff a=
      if a 0=d-e.sum (fun _ k=>k) then p.coeff e else 0 := by
  classical
  have hLift : Finsupp.single 0 (d-e.sum (fun _ k=>k))+e.mapDomain Fin.succ=a ↔
      a 0=d-e.sum (fun _ k=>k) := by
    have hZero : (e.mapDomain Fin.succ) 0=0 := by
      apply Finsupp.mapDomain_of_notMem_range
      simp only [Set.mem_range,not_exists]
      exact fun i=>Fin.succ_ne_zero i
    constructor
    · intro h
      have hh:=congrArg (fun v : Fin (n+1) →₀ ℕ=>v 0) h
      simpa only [Finsupp.add_apply,Finsupp.single_eq_same,hZero,add_zero] using hh.symm
    · intro h
      apply Finsupp.ext
      intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp only [Finsupp.add_apply,Finsupp.single_eq_same,hZero,add_zero,h]
      · rw [homogenizedExponent_succ,he]
  by_cases h : a 0=d-e.sum (fun _ k=>k)
  · rw [if_pos h,←hLift.mpr h]
    exact homogenizeAll_coefficient_recovery d p e
  · rw [if_neg h]
    unfold homogenizeAll
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro f hf
    rw [MvPolynomial.coeff_monomial]
    have hNe : Finsupp.single 0 (d-f.sum (fun _ k=>k))+f.mapDomain Fin.succ≠a := by
      intro hh
      have hfe : f=e := by
        apply Finsupp.ext
        intro i
        have ht:=congrArg (fun v : Fin (n+1) →₀ ℕ=>v i.succ) hh
        rw [homogenizedExponent_succ] at ht
        exact ht.trans (he i).symm
      subst f
      exact h (hLift.mp hh)
    simp only [hNe,ite_false]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma homogenized_perturbation_coefficient_proof {K : Type} [CommRing K] {n : ℕ}
    (d : ℕ) (p : MvPolynomial (Fin n) K) (eta : K) (i : Fin n)
    (a : Fin (n+1) →₀ ℕ) (e : Fin n →₀ ℕ) (he : ∀ j,e j=a j.succ) :
    (homogenizeAll d p+MvPolynomial.C eta*MvPolynomial.X i.succ^d).coeff a=
      (if a 0=d-e.sum (fun _ k=>k) then p.coeff e else 0)+
      (if Finsupp.single i.succ d=a then eta else 0) := by
  classical
  rw [MvPolynomial.coeff_add,homogenizeAll_arbitrary_coefficient d p a e he]
  congr 1
  rw [MvPolynomial.X_pow_eq_monomial,MvPolynomial.C_mul_monomial]
  simp only [mul_one,MvPolynomial.coeff_monomial]
end APSCounting893.Main
end Component_2

open APSCounting893.Main
theorem solution {K : Type} [CommRing K] {n : ℕ}
    (d : ℕ) (p : MvPolynomial (Fin n) K) (eta : K) (i : Fin n)
    (a : Fin (n+1) →₀ ℕ) (e : Fin n →₀ ℕ) (he : ∀ j,e j=a j.succ) :
    (homogenizeAll d p+MvPolynomial.C eta*MvPolynomial.X i.succ^d).coeff a=
      (if a 0=d-e.sum (fun _ k=>k) then p.coeff e else 0)+
      (if Finsupp.single i.succ d=a then eta else 0) := by
  exact homogenized_perturbation_coefficient_proof d p eta i a e he
