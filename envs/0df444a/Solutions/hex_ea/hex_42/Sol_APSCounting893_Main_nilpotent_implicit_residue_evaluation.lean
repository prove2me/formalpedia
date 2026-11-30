-- Prove2me | solution 1 for APSCounting893.Main.nilpotent_implicit_residue_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:44:55.797997+00:00
-- url     : https://prove2.me/submissions/88f698a1-bfe8-4110-a699-04440115e5f9

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.Tactic
import Theorems.hex_47.hex_8e.Thm_APSCounting893_Main_finite_laurent_residue_change
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentEulerLinear_single {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (e : Fin n →₀ ℤ) (a : R) :
    laurentEulerLinear i (AddMonoidAlgebra.single e a)=AddMonoidAlgebra.single e ((e i : R)*a) := by
  change (Finsupp.lsum R (fun e : Fin n →₀ ℤ=>(e i : R) •
    (AddMonoidAlgebra.lsingle e : R →ₗ[R] MultivariateLaurent n R))) (Finsupp.single e a)=_
  rw [Finsupp.lsum_single]
  simp only [LinearMap.smul_apply,AddMonoidAlgebra.lsingle_apply,AddMonoidAlgebra.smul_single,smul_eq_mul]
lemma laurentEulerLinear_leibniz {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (p q : MultivariateLaurent n R) :
    laurentEulerLinear i (p*q)=p*laurentEulerLinear i q+q*laurentEulerLinear i p := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add p q hp hq=>simp only [add_mul,map_add,hp,hq,mul_add];ring
  | single e a=>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero=>simp
    | add p q hp hq=>simp only [mul_add,map_add,hp,hq,add_mul];ring
    | single f b=>
      simp only [AddMonoidAlgebra.single_mul_single,laurentEulerLinear_single,Finsupp.add_apply,
        Int.cast_add]
      rw [add_comm f e,←AddMonoidAlgebra.single_add]
      congr 1
      ring
noncomputable def laurentEuler {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    Derivation R (MultivariateLaurent n R) (MultivariateLaurent n R) where
  toLinearMap:=laurentEulerLinear i
  map_one_eq_zero':=by
    change laurentEulerLinear i (AddMonoidAlgebra.single 0 1)=0
    simp [laurentEulerLinear_single]
  leibniz':=by
    intro p q
    simpa only [smul_eq_mul] using laurentEulerLinear_leibniz i p q
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def laurentPartial {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    Derivation R (MultivariateLaurent n R) (MultivariateLaurent n R):=
  AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R) • laurentEuler i
lemma laurentPartial_single {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (e : Fin n →₀ ℤ) (a : R) :
    laurentPartial i (AddMonoidAlgebra.single e a)=
      AddMonoidAlgebra.single (e-Finsupp.single i (1 : ℤ)) ((e i : R)*a) := by
  rw [laurentPartial,Derivation.smul_apply]
  change AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R)*
    laurentEulerLinear i (AddMonoidAlgebra.single e a)=_
  rw [laurentEulerLinear_single,AddMonoidAlgebra.single_mul_single,one_mul]
  congr 1
  abel
lemma laurentResidueExponent_apply {n : ℕ} (i : Fin n) : laurentResidueExponent n i=-1:=rfl
lemma laurentResidue_single {R : Type} [CommRing R] {n : ℕ} (e : Fin n →₀ ℤ) (a : R) :
    laurentResidue (AddMonoidAlgebra.single e a)=if e=laurentResidueExponent n then a else 0 := by
  classical
  change Finsupp.single e a (laurentResidueExponent n)=_
  simp only [Finsupp.single_apply]
lemma laurentResidue_partial_eq_zero {R : Type} [CommRing R] {n : ℕ} (i : Fin n) (p : MultivariateLaurent n R) :
    laurentResidue (laurentPartial i p)=0 := by
  classical
  induction p using AddMonoidAlgebra.induction_linear with
  | zero=>simp
  | add p q hp hq=>simp only [map_add,hp,hq,zero_add]
  | single e a=>
    rw [laurentPartial_single,laurentResidue_single]
    by_cases h : e-Finsupp.single i (1 : ℤ)=laurentResidueExponent n
    · have hi:=congrArg (fun b : Fin n →₀ ℤ=>b i) h
      simp only [Finsupp.sub_apply,Finsupp.single_eq_same,laurentResidueExponent_apply] at hi
      have he : e i=0:=by omega
      simp [h,he]
    · simp [h]
lemma laurentResidue_integration_by_parts {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (p q : MultivariateLaurent n R) :
    laurentResidue (laurentPartial i p*q)=-laurentResidue (p*laurentPartial i q) := by
  have hh:=laurentResidue_partial_eq_zero i (p*q)
  rw [Derivation.leibniz,map_add] at hh
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [smul_eq_mul,mul_comm,add_comm] using hh
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
def LaurentNonnegativeAt {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (p : MultivariateLaurent n R) : Prop:=∀ e : Fin n →₀ ℤ,e i < 0 → p.coeff e=0
lemma LaurentNonnegativeAt.zero {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    LaurentNonnegativeAt i (0 : MultivariateLaurent n R) := by intro e he;simp
lemma LaurentNonnegativeAt.single {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (e : Fin n →₀ ℤ) (a : R) (he : 0 ≤ e i) :
    LaurentNonnegativeAt i (AddMonoidAlgebra.single e a) := by
  classical
  intro f hf
  have hn : e≠f:=by intro h;subst f;omega
  simp [AddMonoidAlgebra.coeff_single,Finsupp.single_apply,hn]
lemma LaurentNonnegativeAt.one {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    LaurentNonnegativeAt i (1 : MultivariateLaurent n R) := by
  change LaurentNonnegativeAt i (AddMonoidAlgebra.single 0 1)
  exact LaurentNonnegativeAt.single i 0 1 (by simp)
lemma LaurentNonnegativeAt.add {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p q : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) (hq : LaurentNonnegativeAt i q) :
    LaurentNonnegativeAt i (p+q) := by
  intro e he
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp e he,hq e he,add_zero]
lemma LaurentNonnegativeAt.mul {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p q : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) (hq : LaurentNonnegativeAt i q) :
    LaurentNonnegativeAt i (p*q) := by
  classical
  intro t ht
  rw [AddMonoidAlgebra.coeff_mul,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro e he
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro f hf
  by_cases h : e+f=t
  · have hc:=congrArg (fun d : Fin n →₀ ℤ=>d i) h
    simp only [Finsupp.add_apply] at hc
    by_cases heNeg : e i < 0
    · simp only [if_pos h,hp e heNeg,zero_mul]
    · have hfNeg : f i < 0:=by omega
      simp only [if_pos h,hq f hfNeg,mul_zero]
  · simp only [if_neg h]
lemma LaurentNonnegativeAt.pow {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) (k : ℕ) :
    LaurentNonnegativeAt i (p^k) := by
  induction k with
  | zero=>simpa using LaurentNonnegativeAt.one (R:=R) i
  | succ k ih=>simpa only [pow_succ] using ih.mul hp
lemma LaurentNonnegativeAt.residue_eq_zero {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) : laurentResidue p=0 := by
  change p.coeff (laurentResidueExponent n)=0
  exact hp _ (by rw [laurentResidueExponent_apply];decide)
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def laurentCoordinateUnit {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    (MultivariateLaurent n R)ˣ where
  val:=AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) 1
  inv:=AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) 1
  val_inv:=by rw [AddMonoidAlgebra.single_mul_single];simp [AddMonoidAlgebra.one_def]
  inv_val:=by rw [AddMonoidAlgebra.single_mul_single];simp [AddMonoidAlgebra.one_def]
lemma laurentPartial_coordinate {R : Type} [CommRing R] {n : ℕ} (i j : Fin n) :
    laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R)=if i=j then 1 else 0 := by
  classical
  change laurentPartial j (AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) (1 : R))=_
  rw [laurentPartial_single]
  by_cases hij : i=j
  · subst j
    simp [AddMonoidAlgebra.one_def]
  · simp [Finsupp.single_apply,hij]
lemma laurentCoordinate_jacobian {R : Type} [CommRing R] (n : ℕ) :
    laurentJacobian (fun i : Fin n=>(laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))=1 := by
  classical
  change (Matrix.of (fun i j : Fin n=>laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))).det=1
  have hM : Matrix.of (fun i j : Fin n=>laurentPartial j (laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))=1 := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply,laurentPartial_coordinate,Matrix.one_apply]
  rw [hM,Matrix.det_one]
lemma laurentCoordinate_inverse_product {R : Type} [CommRing R] (n : ℕ) :
    (∏ i : Fin n,(↑(laurentCoordinateUnit (R:=R) i)⁻¹ : MultivariateLaurent n R))=
      AddMonoidAlgebra.single (laurentResidueExponent n) 1 := by
  classical
  change (∏ i : Fin n,AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R))=_
  rw [AddMonoidAlgebra.prod_single]
  congr 1
  · ext j
    simp [laurentResidueExponent_apply,Finsupp.single_apply]
  · simp
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def polynomialToLaurent {R : Type} [CommRing R] {n : ℕ} :
    MvPolynomial (Fin n) R →ₐ[R] MultivariateLaurent n R :=
  MvPolynomial.aeval (fun i=>(laurentCoordinateUnit (R:=R) i : MultivariateLaurent n R))
lemma polynomialToLaurent_nonnegative {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (i : Fin n) :
    LaurentNonnegativeAt i (polynomialToLaurent p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>
    simp only [polynomialToLaurent,MvPolynomial.aeval_C]
    change LaurentNonnegativeAt i (AddMonoidAlgebra.single 0 a)
    exact LaurentNonnegativeAt.single i 0 a (by simp)
  | add p q hp hq=>simpa only [map_add] using hp.add hq
  | mul_X p j hp=>
    rw [map_mul]
    apply hp.mul
    simp only [polynomialToLaurent,MvPolynomial.aeval_X]
    change LaurentNonnegativeAt i (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : R))
    exact LaurentNonnegativeAt.single i _ _ (by simp [Finsupp.single_apply];split_ifs <;> omega)
lemma polynomialToLaurent_partial {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (j : Fin n) :
    laurentPartial j (polynomialToLaurent p)=polynomialToLaurent (MvPolynomial.pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>
    simp only [polynomialToLaurent,MvPolynomial.aeval_C,MvPolynomial.pderiv_C,map_zero]
    exact (laurentPartial j).map_algebraMap a
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p i hp=>
    have hX : laurentPartial j (polynomialToLaurent (MvPolynomial.X i : MvPolynomial (Fin n) R))=
        polynomialToLaurent (MvPolynomial.pderiv j (MvPolynomial.X i : MvPolynomial (Fin n) R)) := by
      simp only [polynomialToLaurent,MvPolynomial.aeval_X,laurentPartial_coordinate,MvPolynomial.pderiv_X]
      by_cases h : i=j <;> simp [Pi.single_apply,h,eq_comm]
    rw [map_mul,Derivation.leibniz,hp,hX,MvPolynomial.pderiv_mul,map_add,map_mul,map_mul]
    simp only [smul_eq_mul]
    ring
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma LaurentNonnegativeAt.neg {R : Type} [CommRing R] {n : ℕ} {i : Fin n}
    {p : MultivariateLaurent n R} (hp : LaurentNonnegativeAt i p) :
    LaurentNonnegativeAt i (-p) := by
  intro e he
  simp only [AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply,hp e he,neg_zero]
lemma LaurentNonnegativeAt.sum {R ι : Type} [CommRing R] {n : ℕ} {i : Fin n}
    (s : Finset ι) (p : ι → MultivariateLaurent n R)
    (hp : ∀ k ∈ s,LaurentNonnegativeAt i (p k)) :
    LaurentNonnegativeAt i (∑ k ∈ s,p k) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using LaurentNonnegativeAt.zero (R:=R) i
  | @insert a s ha ih=>
    rw [Finset.sum_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).add
      (ih (fun k hk=>hp k (Finset.mem_insert_of_mem hk)))
lemma LaurentNonnegativeAt.prod {R ι : Type} [CommRing R] {n : ℕ} {i : Fin n}
    (s : Finset ι) (p : ι → MultivariateLaurent n R)
    (hp : ∀ k ∈ s,LaurentNonnegativeAt i (p k)) :
    LaurentNonnegativeAt i (∏ k ∈ s,p k) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using LaurentNonnegativeAt.one (R:=R) i
  | @insert a s ha ih=>
    rw [Finset.prod_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).mul
      (ih (fun k hk=>hp k (Finset.mem_insert_of_mem hk)))
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
lemma derivation_unit_log_mul {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (u v : Aˣ) :
    (↑(u*v)⁻¹ : A)*D ↑(u*v)=(↑u⁻¹ : A)*D ↑u+(↑v⁻¹ : A)*D ↑v := by
  rw [mul_inv_rev,Units.val_mul,Units.val_mul,Derivation.leibniz]
  simp only [smul_eq_mul,mul_add]
  calc
    _ = ((↑u⁻¹ : A)*↑u)*((↑v⁻¹ : A)*D ↑v)+((↑v⁻¹ : A)*↑v)*((↑u⁻¹ : A)*D ↑u) := by ring
    _ = _ := by rw [Units.inv_mul,Units.inv_mul,one_mul,one_mul,add_comm]
noncomputable def derivationUnitLogarithm {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) : Additive Aˣ →+ A where
  toFun u:=(↑u.toMul⁻¹ : A)*D ↑u.toMul
  map_zero':=by simp
  map_add':=by
    intro u v
    exact derivation_unit_log_mul D u.toMul v.toMul
lemma derivation_unit_log_zpow {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (u : Aˣ) (m : ℤ) :
    (↑(u^m)⁻¹ : A)*D ↑(u^m)=m • ((↑u⁻¹ : A)*D ↑u) := by
  exact (derivationUnitLogarithm D).map_zsmul m (Additive.ofMul u)
lemma derivation_unit_zpow {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (u : Aˣ) (m : ℤ) :
    D ↑(u^m)=(m : A)*↑(u^m)*(↑u⁻¹ : A)*D ↑u := by
  have hh:=congrArg (fun a : A=>(↑(u^m) : A)*a) (derivation_unit_log_zpow D u m)
  rw [Units.mul_inv_cancel_left] at hh
  simpa only [zsmul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using hh
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
lemma rational_inverse_integer_mul {R : Type} [CommRing R] [Algebra ℚ R] (m : ℤ) (hm : m≠0) :
    algebraMap ℚ R ((m : ℚ)⁻¹)*(m : R)=1 := by
  have hq : (m : ℚ)≠0:=by exact_mod_cast hm
  rw [←map_intCast (algebraMap ℚ R),←map_mul,inv_mul_cancel₀ hq,map_one]
lemma derivation_unit_primitive {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℚ R] [Algebra R A] (D : Derivation R A A) (u : Aˣ) (m : ℤ) (hm : m≠-1) :
    D (algebraMap ℚ R (((m+1 : ℤ) : ℚ)⁻¹) • (↑(u^(m+1)) : A))=
      (↑(u^m) : A)*D ↑u := by
  have hm1 : m+1≠0:=by omega
  let c : R:=algebraMap ℚ R (((m+1 : ℤ) : ℚ)⁻¹)
  have hc : algebraMap R A c*((m+1 : ℤ) : A)=1 := by
    simpa only [map_mul,map_intCast,map_one] using
      congrArg (algebraMap R A) (rational_inverse_integer_mul (R:=R) (m+1) hm1)
  have hu : (↑(u^(m+1)) : A)*(↑u⁻¹ : A)=↑(u^m) := by
    rw [zpow_add,zpow_one,Units.val_mul,mul_assoc,Units.mul_inv,mul_one]
  rw [Derivation.map_smul,derivation_unit_zpow,Algebra.smul_def]
  change algebraMap R A c*_=_
  calc
    _ = (algebraMap R A c*((m+1 : ℤ) : A))*
        ((↑(u^(m+1)) : A)*(↑u⁻¹ : A))*D ↑u := by ring
    _ = _ := by rw [hc,hu,one_mul]
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def finiteNilpotentLog {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℚ R] [Algebra R A] (N : ℕ) (h : A) : A:=
  ∑ k ∈ Finset.range N,algebraMap ℚ R ((-1 : ℚ)^k/(k+1 : ℚ)) • h^(k+1)
lemma finiteNilpotentLog_coefficient {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℚ R] [Algebra R A] (k : ℕ) :
    algebraMap R A (algebraMap ℚ R ((-1 : ℚ)^k/(k+1 : ℚ)))*(k+1 : A)=(-1 : A)^k := by
  have hq : (k+1 : ℚ)≠0:=by exact_mod_cast (Nat.succ_ne_zero k)
  have hh : ((-1 : ℚ)^k/(k+1 : ℚ))*(k+1 : ℚ)=(-1 : ℚ)^k:=div_mul_cancel₀ _ hq
  have hf:=congrArg ((algebraMap R A).comp (algebraMap ℚ R)) hh
  simpa only [map_mul,RingHom.comp_apply,map_add,map_natCast,map_one,map_pow,map_neg] using hf
lemma finiteNilpotentLog_derivation {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℚ R] [Algebra R A] (D : Derivation R A A) (N : ℕ) (h : A) :
    D (finiteNilpotentLog (R:=R) N h)=(∑ k ∈ Finset.range N,(-h)^k)*D h := by
  classical
  rw [finiteNilpotentLog,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Derivation.map_smul,Derivation.leibniz_pow]
  simp only [Nat.add_sub_cancel,nsmul_eq_mul,smul_eq_mul,Algebra.smul_def,map_natCast,Nat.cast_add,Nat.cast_one]
  calc
    _ = (algebraMap R A (algebraMap ℚ R ((-1 : ℚ)^k/(k+1 : ℚ)))*(k+1 : A))*h^k*D h := by
      simp only [eq_natCast,Nat.cast_add,Nat.cast_one]
      ring
    _ = (-1 : A)^k*h^k*D h := by rw [finiteNilpotentLog_coefficient]
    _ = _ := by rw [←mul_pow,neg_one_mul]
lemma nilpotent_geometric_inverse {A : Type} [CommRing A] (u : Aˣ) (N : ℕ)
    (hNil : ((u : A)-1)^N=0) :
    (∑ k ∈ Finset.range N,(-((u : A)-1))^k)=(↑u⁻¹ : A) := by
  have hNeg : (-((u : A)-1))^N=0:=by rw [neg_pow,hNil,mul_zero]
  have hG:=geom_sum_mul_neg (-((u : A)-1)) N
  have hU : 1-(-((u : A)-1))=(u : A):=by ring
  rw [hU,hNeg,sub_zero] at hG
  calc
    _ = (∑ k ∈ Finset.range N,(-((u : A)-1))^k)*((u : A)*(↑u⁻¹ : A)) := by rw [Units.mul_inv,mul_one]
    _ = _ := by rw [←mul_assoc,hG,one_mul]
lemma finiteNilpotentLog_unit_derivation {R A : Type} [CommRing R] [CommRing A]
    [Algebra ℚ R] [Algebra R A] (D : Derivation R A A) (u : Aˣ) (N : ℕ)
    (hNil : ((u : A)-1)^N=0) :
    D (finiteNilpotentLog (R:=R) N ((u : A)-1))=(↑u⁻¹ : A)*D ↑u := by
  rw [finiteNilpotentLog_derivation,nilpotent_geometric_inverse u N hNil]
  simp only [map_sub,Derivation.map_one_eq_zero,sub_zero]
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma nilpotent_polynomial_laurent_isUnit {R : Type} [CommRing R] {n : ℕ}
    (s : R) (hs : IsNilpotent s) (p : MvPolynomial (Fin n) R) (j : Fin n) :
    IsUnit (polynomialToLaurent (MvPolynomial.X j+MvPolynomial.C s*p)) := by
  have hNil : IsNilpotent (algebraMap R (MultivariateLaurent n R) s*polynomialToLaurent p) :=
    (Commute.all _ _).isNilpotent_mul_right (hs.map (algebraMap R (MultivariateLaurent n R)))
  simpa only [map_add,map_mul,polynomialToLaurent,MvPolynomial.aeval_X,MvPolynomial.aeval_C] using
    hNil.isUnit_add_left_of_commute (laurentCoordinateUnit (R:=R) j).isUnit (Commute.all _ _)
lemma laurent_coordinate_inverse_nonnegative {R : Type} [CommRing R] {n : ℕ}
    (i j : Fin n) (hij : i≠j) :
    LaurentNonnegativeAt i (↑(laurentCoordinateUnit (R:=R) j)⁻¹ : MultivariateLaurent n R) := by
  change LaurentNonnegativeAt i (AddMonoidAlgebra.single (-Finsupp.single j (1 : ℤ)) (1 : R))
  apply LaurentNonnegativeAt.single
  simp [Finsupp.single_apply,Ne.symm hij]
lemma nilpotent_laurent_coordinate_ratio {R : Type} [CommRing R] {n : ℕ}
    (s : R) (hs : IsNilpotent s) (p : MvPolynomial (Fin n) R) (j : Fin n)
    (u : (MultivariateLaurent n R)ˣ)
    (hu : (u : MultivariateLaurent n R)=polynomialToLaurent (MvPolynomial.X j+MvPolynomial.C s*p)) :
    IsNilpotent ((u : MultivariateLaurent n R)*(↑(laurentCoordinateUnit (R:=R) j)⁻¹ : MultivariateLaurent n R)-1) := by
  have hh : (u : MultivariateLaurent n R)*(↑(laurentCoordinateUnit (R:=R) j)⁻¹ : MultivariateLaurent n R)-1=
      algebraMap R (MultivariateLaurent n R) s*
        (polynomialToLaurent p*(↑(laurentCoordinateUnit (R:=R) j)⁻¹ : MultivariateLaurent n R)) := by
    rw [hu]
    simp only [map_add,map_mul,polynomialToLaurent,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
    rw [add_mul,Units.mul_inv]
    ring
  rw [hh]
  exact (Commute.all _ _).isNilpotent_mul_right (hs.map (algebraMap R (MultivariateLaurent n R)))
lemma nilpotent_laurent_inverse_nonnegative {R : Type} [CommRing R] {n : ℕ}
    (s : R) (hs : IsNilpotent s) (p : MvPolynomial (Fin n) R) (i j : Fin n) (hij : i≠j)
    (u : (MultivariateLaurent n R)ˣ)
    (hu : (u : MultivariateLaurent n R)=polynomialToLaurent (MvPolynomial.X j+MvPolynomial.C s*p)) :
    LaurentNonnegativeAt i (↑u⁻¹ : MultivariateLaurent n R) := by
  let v:=laurentCoordinateUnit (R:=R) j
  let b:=u/v
  have hb : IsNilpotent ((b : MultivariateLaurent n R)-1) := by
    exact nilpotent_laurent_coordinate_ratio s hs p j u hu
  obtain ⟨N,hN⟩:=hb
  have hGeom:=nilpotent_geometric_inverse b N hN
  have hInv : (↑u⁻¹ : MultivariateLaurent n R)=(↑v⁻¹ : MultivariateLaurent n R)*
      (∑ k ∈ Finset.range N,(-((b : MultivariateLaurent n R)-1))^k) := by
    rw [hGeom]
    change (↑u⁻¹ : MultivariateLaurent n R)=↑v⁻¹*↑((u/v)⁻¹)
    simp [div_eq_mul_inv,mul_assoc]
  rw [hInv]
  apply (laurent_coordinate_inverse_nonnegative i j hij).mul
  apply LaurentNonnegativeAt.sum
  intro k hk
  apply LaurentNonnegativeAt.pow
  apply LaurentNonnegativeAt.neg
  have hRatio : (b : MultivariateLaurent n R)-1=
      algebraMap R (MultivariateLaurent n R) s*(polynomialToLaurent p*(↑v⁻¹ : MultivariateLaurent n R)) := by
    change (u : MultivariateLaurent n R)*↑v⁻¹-1=_
    rw [hu]
    simp only [map_add,map_mul,polynomialToLaurent,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
    change ((v : MultivariateLaurent n R)+_)*↑v⁻¹-1=_
    rw [add_mul,Units.mul_inv]
    ring
  rw [hRatio]
  have hS : LaurentNonnegativeAt i (algebraMap R (MultivariateLaurent n R) s) := by
    change LaurentNonnegativeAt i (AddMonoidAlgebra.single 0 s)
    exact LaurentNonnegativeAt.single i 0 s (by simp)
  exact hS.mul ((polynomialToLaurent_nonnegative p i).mul (laurent_coordinate_inverse_nonnegative i j hij))
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def squarePolynomialPresentation {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) R) :
    Algebra.PreSubmersivePresentation R
      (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range H)) (Fin n) (Fin n) where
  toPresentation:=Algebra.Presentation.naive (v:=H)
  map:=id
  map_inj:=Function.injective_id
lemma squarePolynomialPresentation_jacobian {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) R) :
    (squarePolynomialPresentation H).jacobian=
      Ideal.Quotient.mk (Ideal.span (Set.range H))
        (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det := by
  classical
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hM : (squarePolynomialPresentation H).jacobiMatrix=
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).transpose := by
    ext i j
    simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply,squarePolynomialPresentation,
      Algebra.Presentation.naive]
  rw [hM,Matrix.det_transpose]
  rfl
lemma jacobian_localized_quotient_etale {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) R) :
    let Q:=MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range H)
    let D : Q:=Ideal.Quotient.mk (Ideal.span (Set.range H))
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det
    Algebra.Etale R (Localization.Away D) := by
  classical
  dsimp only
  let Q:=MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range H)
  let D : Q:=Ideal.Quotient.mk (Ideal.span (Set.range H))
    (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det
  let T:=Localization.Away D
  let P:=squarePolynomialPresentation H
  let B:=Algebra.PreSubmersivePresentation.localizationAway T D
  let C:=B.comp P
  have hUnit : IsUnit C.jacobian := by
    dsimp only [C]
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian]
    rw [Algebra.smul_def]
    change IsUnit ((algebraMap Q T P.jacobian)*(algebraMap Q T D))
    rw [squarePolynomialPresentation_jacobian]
    exact (IsLocalization.Away.algebraMap_isUnit D).mul
      (IsLocalization.Away.algebraMap_isUnit D)
  let S : Algebra.SubmersivePresentation R T (Unit ⊕ Fin n) (Unit ⊕ Fin n):=
    {toPreSubmersivePresentation:=C,jacobian_isUnit:=hUnit}
  haveI : Algebra.IsStandardSmoothOfRelativeDimension 0 R T:=
    S.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialRootLocalizationMap {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    {n : ℕ} (H : Fin n → MvPolynomial (Fin n) R) (x : Fin n → T)
    (hRoot : ∀ i,MvPolynomial.aeval x (H i)=0)
    (hJac : IsUnit (MvPolynomial.aeval x (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det)) :
    Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range H))
      (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det) →ₐ[R] T := by
  classical
  let J:=Ideal.span (Set.range H)
  have hKer : J ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := by
    apply Ideal.span_le.mpr
    rintro p ⟨i,rfl⟩
    exact hRoot i
  let qMap:=Ideal.Quotient.liftₐ J (MvPolynomial.aeval x) (fun p hp=>hKer hp)
  let D:=Ideal.Quotient.mk J (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det
  exact IsLocalization.Away.liftAlgHom D (show IsUnit (qMap D) from hJac)
lemma polynomialRootLocalizationMap_generator {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    {n : ℕ} (H : Fin n → MvPolynomial (Fin n) R) (x : Fin n → T)
    (hRoot : ∀ i,MvPolynomial.aeval x (H i)=0)
    (hJac : IsUnit (MvPolynomial.aeval x (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det))
    (i : Fin n) :
    polynomialRootLocalizationMap H x hRoot hJac
      (algebraMap _ _ (Ideal.Quotient.mk (Ideal.span (Set.range H)) (MvPolynomial.X i)))=x i := by
  simp only [polynomialRootLocalizationMap,IsLocalization.Away.coe_liftAlgHom,
    IsLocalization.Away.lift_eq,Ideal.Quotient.liftₐ_apply,Ideal.Quotient.lift_mk,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.aeval_X]
  change MvPolynomial.aeval x (MvPolynomial.X i)=x i
  exact MvPolynomial.aeval_X x i
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
lemma multivariate_nilpotent_root_unique {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (I : Ideal T) (hI : IsNilpotent I) {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) R)
    (x y : Fin n → T) (hx : ∀ i,MvPolynomial.aeval x (H i)=0)
    (hy : ∀ i,MvPolynomial.aeval y (H i)=0)
    (hX : IsUnit (MvPolynomial.aeval x (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det))
    (hY : IsUnit (MvPolynomial.aeval y (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det))
    (hxy : ∀ i,Ideal.Quotient.mk I (x i)=Ideal.Quotient.mk I (y i)) : x=y := by
  classical
  let J:=Ideal.span (Set.range H)
  let Q:=MvPolynomial (Fin n) R ⧸ J
  let D : Q:=Ideal.Quotient.mk J (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det
  let E:=Localization.Away D
  let g1 : E →ₐ[R] T:=polynomialRootLocalizationMap H x hx hX
  let g2 : E →ₐ[R] T:=polynomialRootLocalizationMap H y hy hY
  have hReduction : (Ideal.Quotient.mkₐ R I).comp g1=(Ideal.Quotient.mkₐ R I).comp g2 := by
    apply IsLocalization.algHom_ext (Submonoid.powers D)
    apply Ideal.Quotient.algHom_ext
    ext i
    change Ideal.Quotient.mk I (polynomialRootLocalizationMap H x hx hX
      (algebraMap Q E (Ideal.Quotient.mk J (MvPolynomial.X i))))=
      Ideal.Quotient.mk I (polynomialRootLocalizationMap H y hy hY
      (algebraMap Q E (Ideal.Quotient.mk J (MvPolynomial.X i))))
    rw [polynomialRootLocalizationMap_generator,polynomialRootLocalizationMap_generator]
    exact hxy i
  haveI : Algebra.Etale R E:=jacobian_localized_quotient_etale H
  have hMaps : g1=g2:=Algebra.FormallyUnramified.lift_unique I hI g1 g2 hReduction
  funext i
  have hh:=AlgHom.congr_fun hMaps (algebraMap Q E (Ideal.Quotient.mk J (MvPolynomial.X i)))
  change polynomialRootLocalizationMap H x hx hX _=polynomialRootLocalizationMap H y hy hY _ at hh
  calc
    x i=polynomialRootLocalizationMap H x hx hX
      (algebraMap Q E (Ideal.Quotient.mk J (MvPolynomial.X i))) :=
        (polynomialRootLocalizationMap_generator H x hx hX i).symm
    _ = polynomialRootLocalizationMap H y hy hY
      (algebraMap Q E (Ideal.Quotient.mk J (MvPolynomial.X i))) := hh
    _ = y i:=polynomialRootLocalizationMap_generator H y hy hY i
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma matrix_one_add_nilpotent_smul_isUnit {R : Type} [CommRing R] {n : ℕ}
    (s : R) (hs : IsNilpotent s) (M : Matrix (Fin n) (Fin n) R) :
    IsUnit (1+s • M) := by
  have hM : IsNilpotent (s • M) := by
    obtain ⟨N,hN⟩:=hs
    refine ⟨N,?_⟩
    rw [smul_pow,hN,zero_smul]
  exact hM.isUnit_one_add
lemma nilpotent_polynomial_jacobian_unit {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    {n : ℕ} (s : R) (hs : IsNilpotent s) (P : Fin n → MvPolynomial (Fin n) R)
    (x : Fin n → T) :
    IsUnit (MvPolynomial.aeval x (Matrix.of (fun i j=>
      MvPolynomial.pderiv j (MvPolynomial.X i+MvPolynomial.C s*P i))).det) := by
  classical
  let M : Matrix (Fin n) (Fin n) T:=Matrix.of (fun i j=>MvPolynomial.aeval x (MvPolynomial.pderiv j (P i)))
  have hM : (MvPolynomial.aeval x).mapMatrix (Matrix.of (fun i j=>
      MvPolynomial.pderiv j (MvPolynomial.X i+MvPolynomial.C s*P i)))=
      1+(algebraMap R T s) • M := by
    apply Matrix.ext
    intro i j
    change MvPolynomial.aeval x (MvPolynomial.pderiv j (MvPolynomial.X i+MvPolynomial.C s*P i))=
      (if i=j then 1 else 0)+(algebraMap R T s)*MvPolynomial.aeval x (MvPolynomial.pderiv j (P i))
    simp [MvPolynomial.pderiv_X,Pi.single_apply,eq_comm]
  rw [AlgHom.map_det,hM]
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (matrix_one_add_nilpotent_smul_isUnit _ (hs.map (algebraMap R T)) M)
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
lemma nilpotent_polynomial_system_root_unique {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    {n : ℕ} (s : R) (hs : IsNilpotent s) (P : Fin n → MvPolynomial (Fin n) R)
    (x y : Fin n → T)
    (hx : ∀ i,MvPolynomial.aeval x (MvPolynomial.X i+MvPolynomial.C s*P i)=0)
    (hy : ∀ i,MvPolynomial.aeval y (MvPolynomial.X i+MvPolynomial.C s*P i)=0) : x=y := by
  classical
  let I : Ideal T:=Ideal.span {algebraMap R T s}
  have hI : IsNilpotent I := by
    obtain ⟨N,hN⟩:=hs.map (algebraMap R T)
    refine ⟨N,?_⟩
    change (Ideal.span {algebraMap R T s})^N=0
    rw [Ideal.span_singleton_pow,hN]
    simp
  have hS : Ideal.Quotient.mk I (algebraMap R T s)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hRootMod : ∀ z : Fin n → T,
      (∀ i,MvPolynomial.aeval z (MvPolynomial.X i+MvPolynomial.C s*P i)=0) →
      ∀ i,Ideal.Quotient.mk I (z i)=0 := by
    intro z hz i
    have h:=congrArg (Ideal.Quotient.mk I) (hz i)
    simpa [hS] using h
  exact multivariate_nilpotent_root_unique I hI
    (fun i=>MvPolynomial.X i+MvPolynomial.C s*P i) x y hx hy
    (nilpotent_polynomial_jacobian_unit s hs P x)
    (nilpotent_polynomial_jacobian_unit s hs P y)
    (fun i=>(hRootMod x hx i).trans (hRootMod y hy i).symm)
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma nilpotent_polynomial_quotient_evaluation {R : Type} [CommRing R] {n : ℕ}
    (s : R) (hs : IsNilpotent s) (P : Fin n → MvPolynomial (Fin n) R)
    (rho : Fin n → R)
    (hRho : ∀ i,MvPolynomial.aeval rho (MvPolynomial.X i+MvPolynomial.C s*P i)=0)
    (q : MvPolynomial (Fin n) R) :
    q-MvPolynomial.C (MvPolynomial.aeval rho q) ∈
      Ideal.span (Set.range (fun i=>MvPolynomial.X i+MvPolynomial.C s*P i)) := by
  classical
  let H : Fin n → MvPolynomial (Fin n) R:=fun i=>MvPolynomial.X i+MvPolynomial.C s*P i
  let J:=Ideal.span (Set.range H)
  let B:=MvPolynomial (Fin n) R ⧸ J
  let x : Fin n → B:=fun i=>Ideal.Quotient.mk J (MvPolynomial.X i)
  let y : Fin n → B:=fun i=>algebraMap R B (rho i)
  have hXMap : MvPolynomial.aeval x=Ideal.Quotient.mkₐ R J := by
    ext i
    simp only [MvPolynomial.aeval_X]
    rfl
  have hYMap : MvPolynomial.aeval y=(Algebra.ofId R B).comp (MvPolynomial.aeval rho) := by
    ext i
    simp [y]
  have hx : ∀ i,MvPolynomial.aeval x (H i)=0 := by
    intro i
    rw [hXMap]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have hy : ∀ i,MvPolynomial.aeval y (H i)=0 := by
    intro i
    rw [hYMap]
    change algebraMap R B (MvPolynomial.aeval rho (H i))=0
    rw [hRho i,map_zero]
  have hxy : x=y:=nilpotent_polynomial_system_root_unique s hs P x y hx hy
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mk J (q-MvPolynomial.C (MvPolynomial.aeval rho q))=0
  rw [map_sub]
  have hEval : Ideal.Quotient.mk J q=algebraMap R B (MvPolynomial.aeval rho q) := by
    calc
      Ideal.Quotient.mk J q=MvPolynomial.aeval x q:=AlgHom.congr_fun hXMap.symm q
      _ = MvPolynomial.aeval y q:=by rw [hxy]
      _ = algebraMap R B (MvPolynomial.aeval rho q):=AlgHom.congr_fun hYMap q
  rw [hEval]
  change algebraMap R B (MvPolynomial.aeval rho q)-algebraMap R B (MvPolynomial.aeval rho q)=0
  exact sub_self _
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma nilpotent_residue_generator_zero {R : Type} [CommRing R] {n : ℕ}
    (s : R) (hs : IsNilpotent s) (P : Fin n → MvPolynomial (Fin n) R)
    (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hu : ∀ i,(u i : MultivariateLaurent n R)=
      polynomialToLaurent (MvPolynomial.X i+MvPolynomial.C s*P i))
    (q a : MvPolynomial (Fin n) R) (i : Fin n) :
    laurentResidue (polynomialToLaurent (q*(MvPolynomial.X i+MvPolynomial.C s*P i)*a)*
      ∏ j : Fin n,(↑(u j)⁻¹ : MultivariateLaurent n R))=0 := by
  classical
  simp only [map_mul]
  rw [←hu i,←Finset.mul_prod_erase Finset.univ
    (fun j=>(↑(u j)⁻¹ : MultivariateLaurent n R)) (Finset.mem_univ i)]
  have hCancel : polynomialToLaurent q*(u i : MultivariateLaurent n R)*polynomialToLaurent a*
      ((↑(u i)⁻¹ : MultivariateLaurent n R)*
        ∏ j ∈ Finset.univ.erase i,(↑(u j)⁻¹ : MultivariateLaurent n R))=
      polynomialToLaurent (q*a)*∏ j ∈ Finset.univ.erase i,(↑(u j)⁻¹ : MultivariateLaurent n R) := by
    rw [map_mul]
    calc
      _ = polynomialToLaurent q*polynomialToLaurent a*
        ((u i : MultivariateLaurent n R)*↑(u i)⁻¹)*
          ∏ j ∈ Finset.univ.erase i,(↑(u j)⁻¹ : MultivariateLaurent n R) := by ring
      _ = _ := by rw [Units.mul_inv,mul_one]
  rw [hCancel]
  apply LaurentNonnegativeAt.residue_eq_zero (i:=i)
  apply (polynomialToLaurent_nonnegative (q*a) i).mul
  apply LaurentNonnegativeAt.prod
  intro j hj
  exact nilpotent_laurent_inverse_nonnegative s hs (P j) i j
    (Ne.symm (Finset.mem_erase.mp hj).1) (u j) (hu j)
lemma nilpotent_residue_ideal_zero {R : Type} [CommRing R] {n : ℕ}
    (s : R) (hs : IsNilpotent s) (P : Fin n → MvPolynomial (Fin n) R)
    (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hu : ∀ i,(u i : MultivariateLaurent n R)=
      polynomialToLaurent (MvPolynomial.X i+MvPolynomial.C s*P i))
    (q a : MvPolynomial (Fin n) R)
    (hq : q ∈ Ideal.span (Set.range (fun i=>MvPolynomial.X i+MvPolynomial.C s*P i))) :
    laurentResidue (polynomialToLaurent (q*a)*
      ∏ j : Fin n,(↑(u j)⁻¹ : MultivariateLaurent n R))=0 := by
  have hAll : ∀ r : MvPolynomial (Fin n) R,
      laurentResidue (polynomialToLaurent (r*q*a)*
        ∏ j : Fin n,(↑(u j)⁻¹ : MultivariateLaurent n R))=0 := by
    induction hq using Submodule.span_induction with
    | mem q hq=>
      obtain ⟨i,rfl⟩:=hq
      intro r
      exact nilpotent_residue_generator_zero s hs P u hu r a i
    | zero=>intro r;simp
    | add q1 q2 h1 h2 ih1 ih2=>
      intro r
      simp only [mul_add,add_mul,map_add,ih1 r,ih2 r,add_zero]
    | smul c q hq ih=>
      intro r
      simpa only [smul_eq_mul,←mul_assoc] using ih (r*c)
  simpa only [one_mul] using hAll 1
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentJacobianMultilinear_apply {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) :
    laurentJacobianMultilinear F=laurentJacobian F:=rfl
lemma laurentJacobianResidueMultilinear_apply {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) :
    laurentJacobianResidueMultilinear F=laurentResidue (laurentJacobian F):=rfl
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomialToLaurent_jacobian {R : Type} [CommRing R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) R) :
    polynomialToLaurent (Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det=
      laurentJacobian (fun i=>polynomialToLaurent (H i)) := by
  classical
  rw [AlgHom.map_det]
  change (Matrix.of (fun i j=>polynomialToLaurent (MvPolynomial.pderiv j (H i)))).det=_
  congr 1
  apply Matrix.ext
  intro i j
  exact (polynomialToLaurent_partial (H i) j).symm
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def laurentUnitExponentHom {R : Type} [CommRing R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) :
    Multiplicative (Fin n →₀ ℤ) →* MultivariateLaurent n R where
  toFun e:=↑(∏ i : Fin n,u i^(e.toAdd i))
  map_one':=by simp
  map_mul':=by
    intro e f
    change (↑(∏ i : Fin n,u i^((e.toAdd+f.toAdd) i)) : MultivariateLaurent n R)=_
    simp only [Finsupp.add_apply,zpow_add,Finset.prod_mul_distrib,Units.val_mul]
noncomputable def laurentEvalUnits {R : Type} [CommRing R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) :
    MultivariateLaurent n R →ₐ[R] MultivariateLaurent n R:=
  AddMonoidAlgebra.lift R (MultivariateLaurent n R) (Fin n →₀ ℤ) (laurentUnitExponentHom u)
lemma laurentEvalUnits_single {R : Type} [CommRing R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) (e : Fin n →₀ ℤ) (a : R) :
    laurentEvalUnits u (AddMonoidAlgebra.single e a)=
      a • (∏ i : Fin n,(↑(u i^(e i)) : MultivariateLaurent n R)) := by
  rw [laurentEvalUnits,AddMonoidAlgebra.lift_single]
  change a • (↑(∏ i : Fin n,u i^(e i)) : MultivariateLaurent n R)=_
  rw [Units.coe_prod]
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurentEvalUnits_apply {R : Type} [CommRing R] {n : ℕ}
    (u : Fin n → (MultivariateLaurent n R)ˣ) (p : MultivariateLaurent n R) :
    laurentEvalUnits u p=p.coeff.sum (fun e a=>a •
      (∏ i : Fin n,(↑(u i^(e i)) : MultivariateLaurent n R))) := by
  rw [laurentEvalUnits,AddMonoidAlgebra.lift_apply]
  have he : ∀ (e : Fin n →₀ ℤ) (a : R),
      a • laurentUnitExponentHom u (Multiplicative.ofAdd e)=
        a • (∏ i : Fin n,(↑(u i^(e i)) : MultivariateLaurent n R)) := by
    intro e a
    change a • (↑(∏ i : Fin n,u i^(e i)) : MultivariateLaurent n R)=_
    rw [Units.coe_prod]
  simp only [he]
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
namespace APSCounting893.Main
lemma laurent_pole_from_change {R : Type} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hNil : ∀ i,IsNilpotent ((u i : MultivariateLaurent n R)*
      AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) 1-1)) :
    laurentResidue ((∏ i : Fin n,(↑(u i)⁻¹ : MultivariateLaurent n R))*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R)))=1 := by
  classical
  let p : MultivariateLaurent n R:=AddMonoidAlgebra.single (laurentResidueExponent n) 1
  have h:=finite_laurent_residue_change u hNil p
  rw [←laurentEvalUnits_apply] at h
  have hEval : laurentEvalUnits u p=∏ i : Fin n,(↑(u i)⁻¹ : MultivariateLaurent n R) := by
    rw [laurentEvalUnits_single]
    simp [laurentResidueExponent_apply]
  rw [hEval] at h
  simpa [p,laurentResidue_single] using h
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma nilpotent_root_residue_weighted {R : Type} [CommRing R] {n : ℕ}
    (s : R) (hs : IsNilpotent s) (P : Fin n → MvPolynomial (Fin n) R)
    (rho : Fin n → R)
    (hRho : ∀ i,MvPolynomial.aeval rho (MvPolynomial.X i+MvPolynomial.C s*P i)=0)
    (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hu : ∀ i,(u i : MultivariateLaurent n R)=
      polynomialToLaurent (MvPolynomial.X i+MvPolynomial.C s*P i))
    (q a : MvPolynomial (Fin n) R) :
    laurentResidue (polynomialToLaurent (q*a)*∏ j : Fin n,(↑(u j)⁻¹ : MultivariateLaurent n R))=
      MvPolynomial.aeval rho q*
        laurentResidue (polynomialToLaurent a*∏ j : Fin n,(↑(u j)⁻¹ : MultivariateLaurent n R)) := by
  have hMem:=nilpotent_polynomial_quotient_evaluation s hs P rho hRho q
  have hZero:=nilpotent_residue_ideal_zero s hs P u hu _ a hMem
  simp only [sub_mul,map_sub] at hZero
  have hConst :
      laurentResidue (polynomialToLaurent (MvPolynomial.C (MvPolynomial.aeval rho q)*a)*
        ∏ j : Fin n,(↑(u j)⁻¹ : MultivariateLaurent n R))=
      MvPolynomial.aeval rho q*
        laurentResidue (polynomialToLaurent a*∏ j : Fin n,(↑(u j)⁻¹ : MultivariateLaurent n R)) := by
    simp only [map_mul,polynomialToLaurent,MvPolynomial.aeval_C]
    rw [mul_assoc]
    rw [←Algebra.smul_def,map_smul,smul_eq_mul]
  rw [hConst] at hZero
  exact sub_eq_zero.mp hZero
lemma nilpotent_root_residue {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (s : R) (hs : IsNilpotent s) (P : Fin n → MvPolynomial (Fin n) R)
    (rho : Fin n → R)
    (hRho : ∀ i,MvPolynomial.aeval rho (MvPolynomial.X i+MvPolynomial.C s*P i)=0)
    (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hu : ∀ i,(u i : MultivariateLaurent n R)=
      polynomialToLaurent (MvPolynomial.X i+MvPolynomial.C s*P i))
    (q : MvPolynomial (Fin n) R) :
    laurentResidue (polynomialToLaurent q*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R))*
      ∏ j : Fin n,(↑(u j)⁻¹ : MultivariateLaurent n R))=MvPolynomial.aeval rho q := by
  let H : Fin n → MvPolynomial (Fin n) R:=fun i=>MvPolynomial.X i+MvPolynomial.C s*P i
  let a : MvPolynomial (Fin n) R:=(Matrix.of (fun i j=>MvPolynomial.pderiv j (H i))).det
  have hJac : polynomialToLaurent a=laurentJacobian (fun i=>(u i : MultivariateLaurent n R)) := by
    rw [polynomialToLaurent_jacobian]
    congr 1
    funext i
    exact (hu i).symm
  have hOne : laurentResidue (polynomialToLaurent a*
      ∏ j : Fin n,(↑(u j)⁻¹ : MultivariateLaurent n R))=1 := by
    rw [hJac,mul_comm]
    exact laurent_pole_from_change u (fun i=>nilpotent_laurent_coordinate_ratio s hs (P i) i (u i) (hu i))
  have h:=nilpotent_root_residue_weighted s hs P rho hRho u hu q a
  rw [hOne,mul_one] at h
  simpa only [map_mul,hJac] using h
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
lemma nilpotent_implicit_residue_evaluation_proof {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (s : R) (hs : IsNilpotent s) (P : Fin n → MvPolynomial (Fin n) R)
    (rho : Fin n → R)
    (hRho : ∀ i,MvPolynomial.aeval rho (MvPolynomial.X i+MvPolynomial.C s*P i)=0)
    (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hu : ∀ i,(u i : MultivariateLaurent n R)=
      MvPolynomial.aeval
        (fun j : Fin n=>AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : R))
        (MvPolynomial.X i+MvPolynomial.C s*P i))
    (q : MvPolynomial (Fin n) R) :
    laurentResidue (MvPolynomial.aeval
        (fun j : Fin n=>AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : R)) q*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R))*
      ∏ j : Fin n,(↑(u j)⁻¹ : MultivariateLaurent n R))=MvPolynomial.aeval rho q := by
  exact nilpotent_root_residue s hs P rho hRho u hu q
end APSCounting893.Main
end Component_23

open APSCounting893.Main
theorem solution {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (s : R) (hs : IsNilpotent s) (P : Fin n → MvPolynomial (Fin n) R)
    (rho : Fin n → R)
    (hRho : ∀ i,MvPolynomial.aeval rho (MvPolynomial.X i+MvPolynomial.C s*P i)=0)
    (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hu : ∀ i,(u i : MultivariateLaurent n R)=
      MvPolynomial.aeval
        (fun j : Fin n=>AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : R))
        (MvPolynomial.X i+MvPolynomial.C s*P i))
    (q : MvPolynomial (Fin n) R) :
    laurentResidue (MvPolynomial.aeval
        (fun j : Fin n=>AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : R)) q*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R))*
      ∏ j : Fin n,(↑(u j)⁻¹ : MultivariateLaurent n R))=MvPolynomial.aeval rho q := by
  exact nilpotent_implicit_residue_evaluation_proof s hs P rho hRho u hu q
