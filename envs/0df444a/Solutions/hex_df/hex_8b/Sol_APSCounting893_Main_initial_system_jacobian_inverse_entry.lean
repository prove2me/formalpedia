-- Prove2me | solution 1 for APSCounting893.Main.initial_system_jacobian_inverse_entry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:48:41.02777+00:00
-- url     : https://prove2.me/submissions/623ab370-14dd-4b5a-88eb-39f0a282078a

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import Theorems.hex_44.hex_a2.Thm_APSCounting893_Main_initial_system_jacobian_nonsingular
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma lagrange_basis_coefficient_product {K ι : Type} [Field K] [DecidableEq ι] (s : Finset ι) (v : ι → K) (i : ι) (e : ℕ) :
    (Lagrange.basis s v i).coeff e=
      (∏ j ∈ s.erase i,(Polynomial.X-Polynomial.C (v j))).coeff e /
        ∏ j ∈ s.erase i,(v i-v j) := by
  classical
  unfold Lagrange.basis Lagrange.basisDivisor
  rw [Finset.prod_mul_distrib,←map_prod,Polynomial.coeff_C_mul,Finset.prod_inv_distrib,div_eq_mul_inv]
  exact mul_comm _ _
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma vandermonde_inverse_lagrange_coefficients {K : Type} [Field K] {n : ℕ}
    (r : Fin n → K) (hr : Function.Injective r) :
    (Matrix.vandermonde r)⁻¹=Matrix.of (fun i j=>(Lagrange.basis Finset.univ r j).coeff i.val) := by
  classical
  let B : Matrix (Fin n) (Fin n) K:=Matrix.of (fun i j=>(Lagrange.basis Finset.univ r j).coeff i.val)
  have hMul : Matrix.vandermonde r*B=1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.vandermonde_apply,Matrix.of_apply,B]
    have hDegree : (Lagrange.basis Finset.univ r j).natDegree < n := by
      rw [Lagrange.natDegree_basis hr.injOn (Finset.mem_univ j)]
      simp only [Finset.card_univ,Fintype.card_fin]
      have hn:=i.isLt
      omega
    have he:=(Polynomial.eval_eq_sum_range' hDegree (r i))
    rw [←Fin.sum_univ_eq_sum_range] at he
    have hEq : (∑ k : Fin n,r i^k.val*(Lagrange.basis Finset.univ r j).coeff k.val)=
        (Lagrange.basis Finset.univ r j).eval (r i) := by
      rw [he]
      apply Finset.sum_congr rfl
      intro k hk
      exact mul_comm _ _
    rw [hEq]
    by_cases hij : i=j
    · subst j
      rw [Lagrange.eval_basis_self hr.injOn (Finset.mem_univ i)]
      simp
    · rw [Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]
      simp [Matrix.one_apply,hij]
  have hDet : (Matrix.vandermonde r).det≠0:=Matrix.det_vandermonde_ne_zero_iff.mpr hr
  calc
    (Matrix.vandermonde r)⁻¹=(Matrix.vandermonde r)⁻¹*1 := (mul_one _).symm
    _ = (Matrix.vandermonde r)⁻¹*(Matrix.vandermonde r*B) := by rw [hMul]
    _ = B := by rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet),one_mul]
lemma vandermonde_inverse_product_coefficient {K : Type} [Field K] {n : ℕ}
    (r : Fin n → K) (hr : Function.Injective r) (i j : Fin n) :
    (Matrix.vandermonde r)⁻¹ i j=
      (∏ k ∈ Finset.univ.erase j,(Polynomial.X-Polynomial.C (r k))).coeff i.val /
        ∏ k ∈ Finset.univ.erase j,(r j-r k) := by
  rw [vandermonde_inverse_lagrange_coefficients r hr,Matrix.of_apply,
    lagrange_basis_coefficient_product]
end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialSystem_nonselected_linear_nonzero {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i)
    (i : Fin n) (k : ℚ) (hk : k ∈ (A i).erase (r i)) :
    MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm k)≠0 := by
  classical
  have hOutside : ∀ j,k≠r j := by
    intro j hEq
    by_cases hij : i=j
    · subst j
      exact (Finset.mem_erase.mp hk).1 hEq
    · exact (Finset.disjoint_left.mp (hA i j hij)) (Finset.mem_erase.mp hk).2 (hEq.symm ▸ hr j)
  rw [initialAffineLinearForm_eval]
  exact initialSystem_outside_nonzero r k hOutside
lemma initialSystem_jacobian_scale_nonzero {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i) (i : Fin n) :
    (∏ k ∈ (A i).erase (r i),MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm k))≠0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr (fun k hk=>initialSystem_nonselected_linear_nonzero A hA r hr i k hk)
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma initial_system_jacobian_inverse_entry_proof {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i)
    (i j : Fin n) :
    let J : Matrix (Fin n) (Fin n) ℚ:=Matrix.of (fun a b=>MvPolynomial.eval (initialRootCoordinates r)
      (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
    J⁻¹ i j=
      (∏ k ∈ Finset.univ.erase j,(Polynomial.X-Polynomial.C (r k))).coeff i.val /
      ((∏ k ∈ Finset.univ.erase j,(r j-r k))*
        ∏ k ∈ (A j).erase (r j),∏ l : Fin n,(k-r l)) := by
  classical
  dsimp only
  obtain ⟨hFactor,hDet,hLeft,hRight⟩:=initial_system_jacobian_nonsingular A hA r hr
  have hInj : Function.Injective r := by
    intro a b hab
    by_contra hn
    exact (Finset.disjoint_left.mp (hA a b hn)) (hr a) (hab.symm ▸ hr b)
  change Matrix.of (fun a b=>MvPolynomial.eval (initialRootCoordinates r)
    (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))=_ at hFactor
  rw [hFactor,Matrix.mul_inv_rev,Matrix.inv_diagonal,Matrix.mul_diagonal,
    vandermonde_inverse_product_coefficient r hInj]
  have hScale : (∏ k ∈ (A j).erase (r j),
      MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm k))=
      ∏ k ∈ (A j).erase (r j),∏ l : Fin n,(k-r l) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [initialAffineLinearForm_eval]
    simpa only [initialRootCoordinates] using initialSystem_rootPolynomial_eval r k
  let kappa : Fin n → ℚ:=fun a=>∏ k ∈ (A a).erase (r a),
    MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm k)
  have hn : ∀ a,kappa a≠0:=initialSystem_jacobian_scale_nonzero A hA r hr
  let u : (Fin n → ℚ)ˣ:=⟨kappa,fun a=>(kappa a)⁻¹,
    by funext a;exact mul_inv_cancel₀ (hn a),
    by funext a;exact inv_mul_cancel₀ (hn a)⟩
  have hInverse : Ring.inverse kappa j=(kappa j)⁻¹ := by
    exact congrFun (Ring.inverse_unit u) j
  change _*Ring.inverse kappa j=_
  rw [hInverse]
  dsimp only [kappa]
  rw [hScale]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end APSCounting893.Main
end Component_6

open APSCounting893.Main
theorem solution {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i)
    (i j : Fin n) :
    let J : Matrix (Fin n) (Fin n) ℚ:=Matrix.of (fun a b=>MvPolynomial.eval (initialRootCoordinates r)
      (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
    J⁻¹ i j=
      (∏ k ∈ Finset.univ.erase j,(Polynomial.X-Polynomial.C (r k))).coeff i.val /
      ((∏ k ∈ Finset.univ.erase j,(r j-r k))*
        ∏ k ∈ (A j).erase (r j),∏ l : Fin n,(k-r l)) := by
  exact initial_system_jacobian_inverse_entry_proof A hA r hr i j
