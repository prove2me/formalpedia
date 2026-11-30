-- Prove2me | solution 1 for APSCounting893.Main.initial_system_roots_all_extensions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:35:12.347314+00:00
-- url     : https://prove2.me/submissions/8f31aec5-31e8-4240-bad6-38a00699e30d

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialAffineLinearForm_eval {n : ℕ} (k : ℚ) (x : Fin n → ℚ) :
    MvPolynomial.eval x (initialAffineLinearForm k)=k^n+∑ j : Fin n,x j*k^j.val := by
  simp only [initialAffineLinearForm,map_add,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _
lemma initialAffineSystemEquation_eval {n : ℕ} (A : Finset ℚ) (x : Fin n → ℚ) :
    MvPolynomial.eval x (initialAffineSystemEquation A)=∏ k ∈ A,(k^n+∑ j : Fin n,x j*k^j.val) := by
  simp only [initialAffineSystemEquation,map_prod,initialAffineLinearForm_eval]
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Polynomial
lemma initialSystem_rootPolynomial_degree {n : ℕ} (r : Fin n → ℚ) :
    (∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))).natDegree=n := by
  simpa using Polynomial.natDegree_prod_X_sub_C (Finset.univ : Finset (Fin n)) r
lemma initialSystem_rootPolynomial_eval {n : ℕ} (r : Fin n → ℚ) (k : ℚ) :
    k^n+∑ j : Fin n,(∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))).coeff j.val*k^j.val=
      ∏ i : Fin n,(k-r i) := by
  let p : Polynomial ℚ:=∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))
  have hDeg : p.natDegree=n:=initialSystem_rootPolynomial_degree r
  have hMonic : p.Monic:=Polynomial.monic_prod_X_sub_C r Finset.univ
  have hTop : p.coeff n=1:=by rw [←hDeg];exact hMonic.coeff_natDegree
  have hEval:=Polynomial.eval_eq_sum_range (p:=p) k
  rw [hDeg,Finset.sum_range_succ,hTop,one_mul] at hEval
  have hSum : (∑ j : Fin n,p.coeff j.val*k^j.val)=∑ j ∈ Finset.range n,p.coeff j*k^j := by
    exact Fin.sum_univ_eq_sum_range (fun j=>p.coeff j*k^j) n
  change k^n+∑ j : Fin n,p.coeff j.val*k^j.val=_
  rw [hSum,add_comm,←hEval]
  simp only [p,Polynomial.eval_prod,eval_sub,eval_X,eval_C]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Polynomial
lemma initialSystem_selected_root {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    (r i)^n+∑ j : Fin n,(∏ k : Fin n,(Polynomial.X-Polynomial.C (r k))).coeff j.val*(r i)^j.val=0 := by
  rw [initialSystem_rootPolynomial_eval]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact sub_self _
lemma initialSystem_outside_nonzero {n : ℕ} (r : Fin n → ℚ) (k : ℚ) (hk : ∀ i,k≠r i) :
    k^n+∑ j : Fin n,(∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))).coeff j.val*k^j.val≠0 := by
  rw [initialSystem_rootPolynomial_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr (hk i)
lemma initialSystem_block_equations {n : ℕ} (A : Fin n → Finset ℚ) (r : Fin n → ℚ)
    (hr : ∀ i,r i ∈ A i) :
    ∀ i : Fin n,∏ k ∈ A i,
      (k^n+∑ j : Fin n,(∏ l : Fin n,(Polynomial.X-Polynomial.C (r l))).coeff j.val*k^j.val)=0 := by
  intro i
  exact Finset.prod_eq_zero (hr i) (initialSystem_selected_root r i)
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialAffineLinearForm_eval_map {K : Type} [CommRing K] (f : ℚ →+* K) {n : ℕ}
    (k : ℚ) (x : Fin n → K) :
    MvPolynomial.eval x (MvPolynomial.map f (initialAffineLinearForm k))=
      (f k)^n+∑ j : Fin n,x j*(f k)^j.val := by
  simp only [initialAffineLinearForm,map_add,map_sum,map_mul,MvPolynomial.map_C,
    MvPolynomial.map_X,MvPolynomial.eval_C,MvPolynomial.eval_X,map_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _
lemma initialAffineSystemEquation_eval_map {K : Type} [CommRing K] (f : ℚ →+* K) {n : ℕ}
    (A : Finset ℚ) (x : Fin n → K) :
    MvPolynomial.eval x (MvPolynomial.map f (initialAffineSystemEquation A))=
      ∏ k ∈ A,((f k)^n+∑ j : Fin n,x j*(f k)^j.val) := by
  simp only [initialAffineSystemEquation,map_prod,initialAffineLinearForm_eval_map]
lemma initialRootCoordinates_selected_baseChange {K : Type} [CommRing K] (f : ℚ →+* K) {n : ℕ}
    (r : Fin n → ℚ) (i : Fin n) :
    (f (r i))^n+∑ j : Fin n,f (initialRootCoordinates r j)*(f (r i))^j.val=0 := by
  have hh:=congrArg f (initialSystem_selected_root r i)
  simpa only [map_add,map_sum,map_mul,map_pow,map_zero,initialRootCoordinates] using hh
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma vandermonde_affine_system_unique {K : Type} [Field K] {n : ℕ}
    (r : Fin n → K) (hr : Function.Injective r) (x y : Fin n → K)
    (hx : ∀ i : Fin n,(r i)^n+∑ j : Fin n,x j*(r i)^j.val=0)
    (hy : ∀ i : Fin n,(r i)^n+∑ j : Fin n,y j*(r i)^j.val=0) : x=y := by
  classical
  have hh : x-y=0:=Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hr (by
    intro i
    simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    have hX:=hx i
    have hY:=hy i
    linear_combination hX-hY)
  exact sub_eq_zero.mp hh
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_system_all_extension_roots_proof {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (x : Fin n → K) :
    (∀ i : Fin n,MvPolynomial.eval x
      (MvPolynomial.map (algebraMap ℚ K) (initialAffineSystemEquation (A i)))=0) ↔
      ∃ r : Fin n → ℚ,(∀ i,r i ∈ A i) ∧
        x=(fun j=>algebraMap ℚ K (initialRootCoordinates r j)) := by
  classical
  let f : ℚ →+* K:=algebraMap ℚ K
  constructor
  · intro hx
    have hExists : ∀ i : Fin n,∃ k ∈ A i,(f k)^n+∑ j : Fin n,x j*(f k)^j.val=0 := by
      intro i
      have hh:=hx i
      rw [initialAffineSystemEquation_eval_map] at hh
      exact Finset.prod_eq_zero_iff.mp hh
    choose r hr hRoot using hExists
    have hInj : Function.Injective r := by
      intro i j hij
      by_contra hNe
      exact (Finset.disjoint_left.mp (hA i j hNe)) (hr i) (hij.symm ▸ hr j)
    have hCastInj : Function.Injective (fun i=>f (r i)) := (RingHom.injective f).comp hInj
    refine ⟨r,hr,?_⟩
    exact vandermonde_affine_system_unique (fun i=>f (r i)) hCastInj x
      (fun j=>f (initialRootCoordinates r j)) hRoot (initialRootCoordinates_selected_baseChange f r)
  · rintro ⟨r,hr,rfl⟩
    intro i
    rw [initialAffineSystemEquation_eval_map]
    exact Finset.prod_eq_zero (hr i) (initialRootCoordinates_selected_baseChange f r i)
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialRootCoordinates_injective_on_blocks {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (r s : Fin n → ℚ) (hr : ∀ i,r i ∈ A i) (hs : ∀ i,s i ∈ A i)
    (hCoordinates : initialRootCoordinates r=initialRootCoordinates s) : r=s := by
  classical
  funext i
  have hEq:=congrArg (fun x : Fin n → ℚ=>(r i)^n+∑ j : Fin n,x j*(r i)^j.val) hCoordinates
  have hRoot:=initialSystem_selected_root r i
  change (r i)^n+∑ j : Fin n,initialRootCoordinates r j*(r i)^j.val=0 at hRoot
  rw [hEq] at hRoot
  change (r i)^n+∑ j : Fin n,(∏ k : Fin n,(Polynomial.X-Polynomial.C (s k))).coeff j.val*(r i)^j.val=0 at hRoot
  rw [initialSystem_rootPolynomial_eval] at hRoot
  obtain ⟨j,hj,hZero⟩:=Finset.prod_eq_zero_iff.mp hRoot
  have hVal : r i=s j:=sub_eq_zero.mp hZero
  have hij : i=j := by
    by_contra hn
    exact (Finset.disjoint_left.mp (hA i j hn)) (hr i) (hVal.symm ▸ hs j)
  subst j
  exact hVal
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_system_roots_all_extensions_proof {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) :
    (∀ x : Fin n → K,
      (∀ i : Fin n,MvPolynomial.eval x
        (MvPolynomial.map (algebraMap ℚ K) (initialAffineSystemEquation (A i)))=0) ↔
        ∃ r : Fin n → ℚ,(∀ i,r i ∈ A i) ∧
          x=(fun j=>algebraMap ℚ K (initialRootCoordinates r j))) ∧
      (∀ (r s : Fin n → ℚ),(∀ i,r i ∈ A i) → (∀ i,s i ∈ A i) →
        (fun j=>algebraMap ℚ K (initialRootCoordinates r j))=
          (fun j=>algebraMap ℚ K (initialRootCoordinates s j)) → r=s) := by
  refine ⟨fun x=>initial_system_all_extension_roots_proof A hA x,?_⟩
  intro r s hr hs heq
  apply initialRootCoordinates_injective_on_blocks A hA r s hr hs
  funext j
  exact (RingHom.injective (algebraMap ℚ K)) (congrFun heq j)
end APSCounting893.Main
end Component_7

open APSCounting893.Main
theorem solution {K : Type} [Field K] [Algebra ℚ K] {n : ℕ}
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) :
    (∀ x : Fin n → K,
      (∀ i : Fin n,MvPolynomial.eval x
        (MvPolynomial.map (algebraMap ℚ K) (initialAffineSystemEquation (A i)))=0) ↔
        ∃ r : Fin n → ℚ,(∀ i,r i ∈ A i) ∧
          x=(fun j=>algebraMap ℚ K (initialRootCoordinates r j))) ∧
      (∀ (r s : Fin n → ℚ),(∀ i,r i ∈ A i) → (∀ i,s i ∈ A i) →
        (fun j=>algebraMap ℚ K (initialRootCoordinates r j))=
          (fun j=>algebraMap ℚ K (initialRootCoordinates s j)) → r=s) := by
  exact initial_system_roots_all_extensions_proof A hA
