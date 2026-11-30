-- Prove2me | solution 1 for APSCounting893.Main.initial_homogeneous_homotopy_roots
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:28:54.050555+00:00
-- url     : https://prove2.me/submissions/1cf3b00b-271e-4f75-94f0-b456b348b638

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Basic
import Theorems.hex_96.hex_55.Thm_APSCounting893_Main_initial_system_finite_homotopy_lifts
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
lemma finite_series_homogeneous_roots {R K : Type} [CommRing R] [CommRing K]
    (f : PowerSeries R →+* K) (hf : Function.Injective f) {n : ℕ}
    (S : Finset (Fin n → PowerSeries R))
    (H : Fin n → MvPolynomial (Fin (n+1)) (Polynomial R))
    (hRoots : ∀ rho∈S,∀ i,MvPolynomial.aeval rho
      (MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial R)))) (H i))=0) :
    ∃ P : Finset (Fin (n+1) → K),P.card=S.card ∧
      ∀ p∈P,p (Fin.last n)=1 ∧ ∀ i,
        MvPolynomial.eval p
          (MvPolynomial.map (f.comp (algebraMap (Polynomial R) (PowerSeries R))) (H i))=0 := by
  classical
  let lift : (Fin n → PowerSeries R) → Fin (n+1) → K:=
    fun rho=>Fin.lastCases 1 (fun j=>f (rho j))
  have hLift : Function.Injective lift := by
    intro rho sigma he
    funext j
    apply hf
    have h:=congrFun he j.castSucc
    simpa only [lift,Fin.lastCases_castSucc] using h
  refine ⟨S.image lift,Finset.card_image_of_injective S hLift,?_⟩
  intro p hp
  obtain ⟨rho,hr,rfl⟩:=Finset.mem_image.mp hp
  refine ⟨by simp only [lift,Fin.lastCases_last],?_⟩
  intro i
  have h:=congrArg f (hRoots rho hr i)
  rw [map_zero] at h
  have hEv : MvPolynomial.eval (lift rho)
      (MvPolynomial.map (f.comp (algebraMap (Polynomial R) (PowerSeries R))) (H i))=
      f (MvPolynomial.eval (Fin.lastCases 1 rho)
        (MvPolynomial.map (algebraMap (Polynomial R) (PowerSeries R)) (H i))) := by
    rw [MvPolynomial.eval_map,MvPolynomial.eval_map,MvPolynomial.eval₂_comp_left]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun k=>?_) j <;> simp [lift]
  rw [hEv,eval_dehomogenize_last_map]
  exact h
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
namespace APSCounting893.Main
noncomputable def initialHomogeneousPolynomial (n : ℕ) (A : Finset ℚ) :
    MvPolynomial (Fin (n+1)) ℚ :=
  ∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j

lemma initialHomogeneousPolynomial_homogeneous (n : ℕ) (A : Finset ℚ) :
    (initialHomogeneousPolynomial n A).IsHomogeneous A.card := by
  classical
  change (∏ k∈A,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j).IsHomogeneous _
  have h:=MvPolynomial.IsHomogeneous.prod A
    (fun k=>∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j)
    (fun _=>1) (fun k hk=>MvPolynomial.IsHomogeneous.sum Finset.univ _ _
      (fun j hj=>(MvPolynomial.isHomogeneous_X ℚ j).C_mul (k^j.val)))
  simpa only [Finset.sum_const,smul_eq_mul,mul_one] using h

lemma initialHomogeneousPolynomial_affine (n : ℕ) (A : Finset ℚ) :
    MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>MvPolynomial.X j))
      (initialHomogeneousPolynomial n A)=initialAffineSystemEquation A := by
  classical
  simp only [initialHomogeneousPolynomial,initialAffineSystemEquation,map_prod]
  apply Finset.prod_congr rfl
  intro k hk
  simp only [map_sum,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,
    Algebra.algebraMap_self,MvPolynomial.algebraMap_eq]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,Fin.val_castSucc,Fin.val_last,mul_one]
  exact add_comm _ _

lemma initialHomogeneousPolynomial_restrict (n : ℕ) (A : Finset ℚ) :
    MvPolynomial.killCompl (Fin.castSucc_injective (n+1))
      (initialHomogeneousPolynomial (n+1) A)=initialHomogeneousPolynomial n A := by
  classical
  simp only [initialHomogeneousPolynomial,map_prod]
  apply Finset.prod_congr rfl
  intro k hk
  simp only [map_sum,map_mul,MvPolynomial.killCompl_C]
  rw [Fin.sum_univ_castSucc]
  have hLast : MvPolynomial.killCompl (Fin.castSucc_injective (n+1))
      (MvPolynomial.X (Fin.last (n+1)) : MvPolynomial (Fin (n+1+1)) ℚ)=0 := by
    have hn : Fin.last (n+1)∉Set.range (Fin.castSucc : Fin (n+1) → Fin (n+1+1)) := by
      rintro ⟨j,hj⟩
      exact Fin.castSucc_ne_last j hj
    simp only [MvPolynomial.killCompl,MvPolynomial.aeval_X,dif_neg hn]
  rw [hLast,mul_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hh:=MvPolynomial.killCompl_rename_app (Fin.castSucc_injective (n+1))
    (MvPolynomial.X j : MvPolynomial (Fin (n+1)) ℚ)
  rw [MvPolynomial.rename_X] at hh
  rw [hh]
  rfl
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_homogeneous_homotopy_roots_proof {K : Type} [CommRing K] {n : ℕ}
    (f : PowerSeries ℚ →+* K) (hf : Function.Injective f)
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (F : Fin n → MvPolynomial (Fin (n+1)) ℚ) :
    ∃ P : Finset (Fin (n+1) → K),P.card=(∏ i : Fin n,(A i).card) ∧
      ∀ p∈P,p (Fin.last n)=1 ∧ ∀ i,
        MvPolynomial.eval p
          (MvPolynomial.map (f.comp (algebraMap (Polynomial ℚ) (PowerSeries ℚ)))
            ((1-MvPolynomial.C Polynomial.X)*
              MvPolynomial.map Polynomial.C (initialHomogeneousPolynomial n (A i))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)))=0 := by
  classical
  let dhR : MvPolynomial (Fin (n+1)) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ:=
    MvPolynomial.aeval (Fin.lastCases 1 (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) ℚ)))
  let dhP : MvPolynomial (Fin (n+1)) (Polynomial ℚ) →ₐ[Polynomial ℚ]
      MvPolynomial (Fin n) (Polynomial ℚ):=
    MvPolynomial.aeval (Fin.lastCases 1
      (fun j : Fin n=>(MvPolynomial.X j : MvPolynomial (Fin n) (Polynomial ℚ))))
  let H : Fin n → MvPolynomial (Fin (n+1)) (Polynomial ℚ):=fun i=>
    (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialHomogeneousPolynomial n (A i))+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)
  have hDH : ∀ i,dhP (H i)=
      (1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A i))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (dhR (F i)) := by
    intro i
    simp only [H,dhP,map_add,map_mul,map_sub,map_one,MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq,dehomogenize_last_coefficient_map,
      initialHomogeneousPolynomial_affine]
    rfl
  obtain ⟨S,hCard,hS⟩:=initial_system_finite_homotopy_lifts A hA (fun i=>dhR (F i))
  have hRoots : ∀ rho∈S,∀ i,MvPolynomial.aeval rho (dhP (H i))=0 := by
    intro rho hr i
    rw [hDH]
    exact ((hS rho).mp hr).1 i
  obtain ⟨P,hPCard,hP⟩:=finite_series_homogeneous_roots f hf S H hRoots
  exact ⟨P,hPCard.trans hCard,hP⟩
end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution {K : Type} [CommRing K] {n : ℕ}
    (f : PowerSeries ℚ →+* K) (hf : Function.Injective f)
    (A : Fin n → Finset ℚ) (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (F : Fin n → MvPolynomial (Fin (n+1)) ℚ) :
    ∃ P : Finset (Fin (n+1) → K),P.card=(∏ i : Fin n,(A i).card) ∧
      ∀ p∈P,p (Fin.last n)=1 ∧ ∀ i,
        MvPolynomial.eval p
          (MvPolynomial.map (f.comp (algebraMap (Polynomial ℚ) (PowerSeries ℚ)))
            ((1-MvPolynomial.C Polynomial.X)*
              MvPolynomial.map Polynomial.C ((∏ k∈A i,∑ j : Fin (n+1),MvPolynomial.C (k^j.val)*MvPolynomial.X j))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F i)))=0 := by
  exact initial_homogeneous_homotopy_roots_proof f hf A hA F
