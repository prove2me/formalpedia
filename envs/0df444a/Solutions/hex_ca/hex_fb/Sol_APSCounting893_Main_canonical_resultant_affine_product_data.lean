-- Prove2me | solution 1 for APSCounting893.Main.canonical_resultant_affine_product_data
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:44:58.928912+00:00
-- url     : https://prove2.me/submissions/39a61f58-dfce-4ebc-9e07-909684d62056

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.PowerSeries.Basic
import Theorems.hex_c1.hex_56.Thm_APSCounting893_Main_degree_indexed_resultant_recovery
import Theorems.hex_cc.hex_63.Thm_APSCounting893_Main_degree_initial_sets_properties
import Theorems.hex_0e.hex_22.Thm_APSCounting893_Main_initial_homogeneous_polynomial_identities
import Theorems.hex_6a.hex_f9.Thm_APSCounting893_Main_truncated_homotopy_factor_degree
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma eval_dehomogenize_last {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (p : MvPolynomial (Fin (n+1)) R) (x : Fin n → S) :
    MvPolynomial.eval₂ f (Fin.lastCases 1 x) p=
      MvPolynomial.eval₂ f x
        (MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) R))) p) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>simp only [map_add,MvPolynomial.eval₂_add,hp,hq]
  | mul_X p j hp=>
    simp only [map_mul,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,MvPolynomial.aeval_X,hp]
    congr 1
    refine Fin.lastCases ?_ (fun k=>?_) j
    · simp
    · simp
lemma eval_dehomogenize_last_map {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (p : MvPolynomial (Fin (n+1)) R) (x : Fin n → S) :
    MvPolynomial.eval (Fin.lastCases 1 x) (MvPolynomial.map (algebraMap R S) p)=
      MvPolynomial.aeval x
        (MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) R))) p) := by
  rw [MvPolynomial.eval_map]
  exact eval_dehomogenize_last _ p x
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma dehomogenize_last_coefficient_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) {n : ℕ} (p : MvPolynomial (Fin (n+1)) R) :
    MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) S)))
      (MvPolynomial.map f p)=
    MvPolynomial.map f
      (MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) R))) p) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>simp only [map_add,hp,hq]
  | mul_X p j hp=>
    simp only [map_mul,MvPolynomial.map_X,MvPolynomial.aeval_X,hp]
    congr 1
    refine Fin.lastCases ?_ (fun k=>?_) j <;> simp
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 400000
open MvPolynomial
namespace APSCounting893.Main
lemma totalDegree_eval₂_bounded_general {K L σ : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial σ L) (D : ℕ)
    (hg : ∀ i, (g i).totalDegree ≤ D) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ D * p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, Function.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  rw [← Finset.sum_mul]
  simpa [Finsupp.sum_fintype, Nat.mul_comm] using Nat.mul_le_mul_right D (le_totalDegree he)

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma canonical_homotopy_dehomogenization (n : ℕ) (A : Finset ℚ)
    (p : MvPolynomial (Fin (n+1)) ℚ) :
    MvPolynomial.aeval (Fin.lastCases 1
      (fun i : Fin n=>(MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial ℚ))))
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
          (∏ k∈A,∑ i : Fin (n+1),MvPolynomial.C (k^i.val)*MvPolynomial.X i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C p)=
    (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation A)+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C
        (MvPolynomial.aeval (Fin.lastCases 1
          (fun i : Fin n=>(MvPolynomial.X i : MvPolynomial (Fin n) ℚ))) p) := by
  have hAffine:=(initial_homogeneous_polynomial_identities n A).2.1
  simpa only [map_add,map_mul,map_sub,map_one,MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq,dehomogenize_last_coefficient_map,hAffine]
lemma empty_polynomial_eval₂_coeff {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (p : MvPolynomial (Fin 0) R) :
    MvPolynomial.eval₂ f (fun k : Fin 0=>Fin.elim0 k) p=f (p.coeff 0) := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp
  | add p q hp hq=>simp only [MvPolynomial.eval₂_add,MvPolynomial.coeff_add,map_add,hp,hq]
  | mul_X p k hp=>exact Fin.elim0 k
lemma zero_dimensional_dehomogenized_scalar (p : MvPolynomial (Fin 1) ℚ) :
    MvPolynomial.eval (fun _ : Fin 1=>(1 : Polynomial ℚ)) (MvPolynomial.map Polynomial.C p)=
      Polynomial.C ((MvPolynomial.aeval (Fin.lastCases 1
        (fun i : Fin 0=>(MvPolynomial.X i : MvPolynomial (Fin 0) ℚ))) p).coeff 0) := by
  let v : Fin 0 → Polynomial ℚ:=fun i=>Fin.elim0 i
  have hPoint : (fun _ : Fin 1=>(1 : Polynomial ℚ))=Fin.lastCases 1 v := by
    funext i
    have hi : i=Fin.last 0:=Subsingleton.elim _ _
    subst i
    rfl
  rw [MvPolynomial.eval_map,hPoint,eval_dehomogenize_last Polynomial.C p v]
  exact empty_polynomial_eval₂_coeff Polynomial.C _
lemma zero_dimensional_initial_scalar (A : Finset ℚ) :
    MvPolynomial.eval (fun _ : Fin 1=>(1 : Polynomial ℚ))
      (MvPolynomial.map Polynomial.C
        (∏ k∈A,∑ i : Fin 1,MvPolynomial.C (k^i.val)*MvPolynomial.X i))=1 := by
  classical
  simp only [map_prod,map_sum,map_mul,Fin.sum_univ_one,Fin.val_zero,pow_zero,
    MvPolynomial.map_C,MvPolynomial.map_X,MvPolynomial.eval_C,MvPolynomial.eval_X,
    map_one,mul_one,one_mul,Finset.prod_const_one]
lemma zero_dimensional_homotopy_scalar (A : Finset ℚ) (p : MvPolynomial (Fin 1) ℚ) :
    MvPolynomial.eval (fun _ : Fin 1=>(1 : Polynomial ℚ))
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
          (∏ k∈A,∑ i : Fin 1,MvPolynomial.C (k^i.val)*MvPolynomial.X i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C p)=
      1-Polynomial.X+Polynomial.X*Polynomial.C ((MvPolynomial.aeval (Fin.lastCases 1
        (fun i : Fin 0=>(MvPolynomial.X i : MvPolynomial (Fin 0) ℚ))) p).coeff 0) := by
  simp only [map_add,map_mul,map_sub,map_one,MvPolynomial.eval_C]
  rw [zero_dimensional_initial_scalar,zero_dimensional_dehomogenized_scalar,mul_one]
lemma dehomogenize_last_totalDegree {n : ℕ} (p : MvPolynomial (Fin (n+1)) ℚ) :
    (MvPolynomial.aeval (Fin.lastCases 1
      (fun i : Fin n=>(MvPolynomial.X i : MvPolynomial (Fin n) ℚ))) p).totalDegree ≤ p.totalDegree := by
  let g : Fin (n+1) → MvPolynomial (Fin n) ℚ:=Fin.lastCases 1 (fun i=>MvPolynomial.X i)
  have hg : ∀ i,(g i).totalDegree ≤ 1 := by
    intro i
    refine Fin.lastCases ?_ (fun k=>?_) i
    · simp [g]
    · simp [g]
  have hh:=totalDegree_eval₂_bounded_general (RingHom.id ℚ) g 1 hg p
  change (MvPolynomial.eval₂ (MvPolynomial.C.comp (RingHom.id ℚ)) g p).totalDegree ≤ 1*p.totalDegree at hh
  simpa only [MvPolynomial.aeval_def,MvPolynomial.algebraMap_eq,RingHom.comp_id,one_mul,g] using hh
lemma eval_canonical_homotopy_affine (n : ℕ) (A : Finset ℚ)
    (p : MvPolynomial (Fin (n+1)) ℚ) (z : Fin n → Polynomial ℚ) :
    MvPolynomial.eval (Fin.lastCases 1 z)
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
          (∏ k∈A,∑ i : Fin (n+1),MvPolynomial.C (k^i.val)*MvPolynomial.X i)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C p)=
    MvPolynomial.eval z
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation A)+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C
          (MvPolynomial.aeval (Fin.lastCases 1
            (fun i : Fin n=>(MvPolynomial.X i : MvPolynomial (Fin n) ℚ))) p)) := by
  have hh:=eval_dehomogenize_last (RingHom.id (Polynomial ℚ))
    ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
        (∏ k∈A,∑ i : Fin (n+1),MvPolynomial.C (k^i.val)*MvPolynomial.X i)+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C p) z
  simpa only [MvPolynomial.eval₂_id,canonical_homotopy_dehomogenization] using hh
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma homogeneous_series_evaluation_map {R K : Type} [CommRing R] [CommRing K]
    (f : PowerSeries R →+* K) {n : ℕ}
    (rho : Fin n → PowerSeries R) (H : MvPolynomial (Fin (n+1)) (Polynomial R)) :
    MvPolynomial.eval (Fin.lastCases 1 (fun j=>f (rho j)))
      (MvPolynomial.map (f.comp (algebraMap (Polynomial R) (PowerSeries R))) H)=
      f (MvPolynomial.aeval (Fin.lastCases 1 rho) H) := by
  rw [MvPolynomial.eval_map,MvPolynomial.aeval_def,MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  refine Fin.lastCases ?_ (fun k=>?_) j <;> simp

lemma homogeneous_series_evaluation_dehomogenize {R : Type} [CommRing R] {n : ℕ}
    (rho : Fin n → PowerSeries R) (H : MvPolynomial (Fin (n+1)) (Polynomial R)) :
    MvPolynomial.aeval (Fin.lastCases 1 rho) H=
      MvPolynomial.aeval rho
        (MvPolynomial.aeval (Fin.lastCases 1
          (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial R)))) H) :=
  eval_dehomogenize_last _ H rho
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialAffineLinearForm_totalDegree {n : ℕ} (k : ℚ) :
    (initialAffineLinearForm (n:=n) k).totalDegree ≤ 1 := by
  classical
  unfold initialAffineLinearForm
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le (by rw [MvPolynomial.totalDegree_C];omega)
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X])
lemma initialAffineSystemEquation_totalDegree {n : ℕ} (A : Finset ℚ) :
    (initialAffineSystemEquation (n:=n) A).totalDegree ≤ A.card := by
  classical
  apply (MvPolynomial.totalDegree_finsetProd A _).trans
  exact (Finset.sum_le_sum (fun k hk=>initialAffineLinearForm_totalDegree k)).trans_eq (by simp)

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
lemma canonical_resultant_affine_product_data_proof
    (d : ℕ → ℕ) (N D : ℕ)
    (F : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin (s+1)) ℚ)
    (hPositive : ∀ k,k ≤ N → 0 < d k)
    (hBound : ∀ k,k ≤ N → d k ≤ D)
    (hF : ∀ s,s ≤ N → ∀ k,(F s k).IsHomogeneous (d k.val))
    (hRestrict : ∀ s,s < N → ∀ k : Fin (s+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (s+1)) (F (s+1) k.castSucc)=F s k) :
    let P : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin s) ℚ:=fun s k=>
      MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (F s k)
    let M : ℕ:=∑ i : Fin (N+1),∏ k∈Finset.univ.erase i,d k.val
    ∃ rho : (s : ℕ) → ℕ → Fin s → PowerSeries ℚ,
      (∀ s,0 < s → s ≤ N → ∀ t (ht : t < ∏ i : Fin s,d i.val),
        let u:=(finPiFinEquiv (n:=fun k : Fin s=>d k.val)).symm ⟨t,ht⟩
        (∀ k,PowerSeries.constantCoeff (rho s t k)=initialRootCoordinates (fun l : Fin s=>
          ((degreeOffset d l.val+(u l).val+1 : ℕ) : ℚ)) k) ∧
        ∀ k : Fin s,MvPolynomial.aeval (rho s t)
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
              (initialAffineSystemEquation (degreeInitialSet d k.val))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P s k.castSucc))=0) ∧
      (∀ s,s ≤ N → ∀ k,(P s k).totalDegree ≤ D) ∧
      let b : Polynomial ℚ:=1-Polynomial.X+Polynomial.X*Polynomial.C ((P 0 0).coeff 0)
      let f : ℕ → ℕ → Polynomial ℚ:=fun s t=>MvPolynomial.eval
        (fun i : Fin (s+1)=>PowerSeries.trunc (M+1) (rho (s+1) t i))
        ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
            (initialAffineSystemEquation (degreeInitialSet d (s+1)))+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P (s+1) (Fin.last (s+1))))
      b.natDegree ≤ 1 ∧
      (∀ s,s < N → ∀ t,t < (∏ i : Fin (s+1),d i.val) → (f s t).natDegree ≤ M*D+1) ∧
      homogeneousResultant (fun i : Fin (N+1)=>d i.val) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          ((b^(∏ k∈Finset.range N,d (k+1))*
            ∏ s∈Finset.range N,
              (∏ t : Fin (∏ i : Fin (s+1),d i.val),f s t.val)^
                (∏ k∈Finset.Ico (s+2) (N+1),d k) : Polynomial ℚ) : PowerSeries ℚ)) := by
  classical
  dsimp only
  let P : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin s) ℚ:=fun s k=>
    MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (F s k)
  let M : ℕ:=∑ i : Fin (N+1),∏ k∈Finset.univ.erase i,d k.val
  let H : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin (s+1)) (Polynomial ℚ):=fun s k=>
    (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
      (∏ a∈degreeInitialSet d k.val,∑ i : Fin (s+1),MvPolynomial.C (a^i.val)*MvPolynomial.X i)+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F s k)
  obtain ⟨lift,hLift,hInject,hResult⟩:=degree_indexed_resultant_recovery d N F hPositive hF hRestrict
  let rho : (s : ℕ) → ℕ → Fin s → PowerSeries ℚ:=
    fun s t=>if ht : t < ∏ i : Fin s,d i.val then lift s ⟨t,ht⟩ else 0
  have hRho (s : ℕ) (t : ℕ) (ht : t < ∏ i : Fin s,d i.val) :
      rho s t=lift s ⟨t,ht⟩ := by simp only [rho,dif_pos ht]
  have hLiftRho (s : ℕ) (t : Fin (∏ i : Fin s,d i.val)) : rho s t.val=lift s t :=
    hRho s t.val t.isLt
  have hDH (s : ℕ) (k : Fin (s+1)) :
      MvPolynomial.aeval (Fin.lastCases 1
        (fun i : Fin s=>(MvPolynomial.X i : MvPolynomial (Fin s) (Polynomial ℚ)))) (H s k)=
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
          (initialAffineSystemEquation (degreeInitialSet d k.val))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P s k) :=
    canonical_homotopy_dehomogenization s (degreeInitialSet d k.val) (F s k)
  have hPDegree : ∀ s,s ≤ N → ∀ k,(P s k).totalDegree ≤ D := by
    intro s hs k
    exact (dehomogenize_last_totalDegree (F s k)).trans
      ((hF s hs k).totalDegree_le.trans (hBound k.val (by have hk:=k.isLt;omega)))
  let b : Polynomial ℚ:=1-Polynomial.X+Polynomial.X*Polynomial.C ((P 0 0).coeff 0)
  let f : ℕ → ℕ → Polynomial ℚ:=fun s t=>MvPolynomial.eval
    (fun i : Fin (s+1)=>PowerSeries.trunc (M+1) (rho (s+1) t i))
    ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
        (initialAffineSystemEquation (degreeInitialSet d (s+1)))+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P (s+1) (Fin.last (s+1))))
  refine ⟨rho,?_,hPDegree,?_⟩
  · intro s hs0 hs t ht
    rw [hRho s t ht]
    refine ⟨(hLift s ⟨t,ht⟩).1,?_⟩
    intro k
    have hh:=(hLift s ⟨t,ht⟩).2 k
    change MvPolynomial.aeval (Fin.lastCases 1 (lift s ⟨t,ht⟩)) (H s k.castSucc)=0 at hh
    rw [homogeneous_series_evaluation_dehomogenize] at hh
    rw [hDH] at hh
    exact hh
  · refine ⟨?_,?_,?_⟩
    · apply Polynomial.natDegree_add_le_of_degree_le
      · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
      · exact Polynomial.natDegree_mul_le.trans (by simpa using (Polynomial.natDegree_X_le (R:=ℚ)))
    · intro s hs t ht
      have hU : (initialAffineSystemEquation (n:=s+1) (degreeInitialSet d (s+1))).totalDegree ≤ D :=
        (initialAffineSystemEquation_totalDegree (degreeInitialSet d (s+1))).trans
          (((degree_initial_sets_properties d).1 (s+1)).le.trans (hBound (s+1) (by omega)))
      exact truncated_homotopy_factor_degree
        (initialAffineSystemEquation (degreeInitialSet d (s+1))) (P (s+1) (Fin.last (s+1)))
        (rho (s+1) t) M D hU (hPDegree (s+1) (by omega) _)
    · have hBase : MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0)=b :=
        zero_dimensional_homotopy_scalar (degreeInitialSet d 0) (F 0 0)
      have hFactor (s : ℕ) (t : Fin (∏ i : Fin (s+1),d i.val)) :
          MvPolynomial.eval (Fin.lastCases 1
            (fun i=>PowerSeries.trunc (M+1) (lift (s+1) t i)))
            (H (s+1) (Fin.last (s+1)))=f s t.val := by
        change _=MvPolynomial.eval
          (fun i : Fin (s+1)=>PowerSeries.trunc (M+1) (rho (s+1) t.val i))
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
              (initialAffineSystemEquation (degreeInitialSet d (s+1)))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C
              (P (s+1) (Fin.last (s+1))))
        rw [hLiftRho (s+1) t]
        exact eval_canonical_homotopy_affine (s+1) (degreeInitialSet d (s+1))
          (F (s+1) (Fin.last (s+1))) _
      have hProducts :
          (∏ s∈Finset.range N,
            (∏ t : Fin (∏ i : Fin (s+1),d i.val),MvPolynomial.eval
              (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (lift (s+1) t i)))
              (H (s+1) (Fin.last (s+1))))^
                (∏ k∈Finset.Ico (s+2) (N+1),d k))=
          ∏ s∈Finset.range N,
            (∏ t : Fin (∏ i : Fin (s+1),d i.val),f s t.val)^
              (∏ k∈Finset.Ico (s+2) (N+1),d k) := by
        apply Finset.prod_congr rfl
        intro s hs
        apply congrArg (fun z : Polynomial ℚ=>z^(∏ k∈Finset.Ico (s+2) (N+1),d k))
        exact Finset.prod_congr rfl (fun t ht=>hFactor s t)
      change homogeneousResultant (fun i : Fin (N+1)=>d i.val) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^(∏ k∈Finset.range N,d (k+1))*
            ∏ s∈Finset.range N,
              (∏ t : Fin (∏ i : Fin (s+1),d i.val),MvPolynomial.eval
                (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (lift (s+1) t i)))
                (H (s+1) (Fin.last (s+1))))^
                  (∏ k∈Finset.Ico (s+2) (N+1),d k) : Polynomial ℚ) : PowerSeries ℚ)) at hResult
      rw [hBase,hProducts] at hResult
      exact hResult
end APSCounting893.Main
end Component_6

open APSCounting893.Main
theorem solution
    (d : ℕ → ℕ) (N D : ℕ)
    (F : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin (s+1)) ℚ)
    (hPositive : ∀ k,k ≤ N → 0 < d k)
    (hBound : ∀ k,k ≤ N → d k ≤ D)
    (hF : ∀ s,s ≤ N → ∀ k,(F s k).IsHomogeneous (d k.val))
    (hRestrict : ∀ s,s < N → ∀ k : Fin (s+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (s+1)) (F (s+1) k.castSucc)=F s k) :
    let P : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin s) ℚ:=fun s k=>
      MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (F s k)
    let M : ℕ:=∑ i : Fin (N+1),∏ k∈Finset.univ.erase i,d k.val
    ∃ rho : (s : ℕ) → ℕ → Fin s → PowerSeries ℚ,
      (∀ s,0 < s → s ≤ N → ∀ t (ht : t < ∏ i : Fin s,d i.val),
        let u:=(finPiFinEquiv (n:=fun k : Fin s=>d k.val)).symm ⟨t,ht⟩
        (∀ k,PowerSeries.constantCoeff (rho s t k)=initialRootCoordinates (fun l : Fin s=>
          ((degreeOffset d l.val+(u l).val+1 : ℕ) : ℚ)) k) ∧
        ∀ k : Fin s,MvPolynomial.aeval (rho s t)
          ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
              (initialAffineSystemEquation (degreeInitialSet d k.val))+
            MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P s k.castSucc))=0) ∧
      (∀ s,s ≤ N → ∀ k,(P s k).totalDegree ≤ D) ∧
      let b : Polynomial ℚ:=1-Polynomial.X+Polynomial.X*Polynomial.C ((P 0 0).coeff 0)
      let f : ℕ → ℕ → Polynomial ℚ:=fun s t=>MvPolynomial.eval
        (fun i : Fin (s+1)=>PowerSeries.trunc (M+1) (rho (s+1) t i))
        ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
            (initialAffineSystemEquation (degreeInitialSet d (s+1)))+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P (s+1) (Fin.last (s+1))))
      b.natDegree ≤ 1 ∧
      (∀ s,s < N → ∀ t,t < (∏ i : Fin (s+1),d i.val) → (f s t).natDegree ≤ M*D+1) ∧
      homogeneousResultant (fun i : Fin (N+1)=>d i.val) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          ((b^(∏ k∈Finset.range N,d (k+1))*
            ∏ s∈Finset.range N,
              (∏ t : Fin (∏ i : Fin (s+1),d i.val),f s t.val)^
                (∏ k∈Finset.Ico (s+2) (N+1),d k) : Polynomial ℚ) : PowerSeries ℚ)) := by
  exact canonical_resultant_affine_product_data_proof d N D F hPositive hBound hF hRestrict
