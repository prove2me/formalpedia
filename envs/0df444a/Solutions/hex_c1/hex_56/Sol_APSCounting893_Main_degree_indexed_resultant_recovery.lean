-- Prove2me | solution 1 for APSCounting893.Main.degree_indexed_resultant_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:23:13.257257+00:00
-- url     : https://prove2.me/submissions/60f71412-a718-447d-9f00-fb084e9ab6f7

import Theorems.hex_cc.hex_63.Thm_APSCounting893_Main_degree_initial_sets_properties
import Theorems.hex_42.hex_ff.Thm_APSCounting893_Main_degree_initial_tuple_product
import Theorems.hex_61.hex_a4.Thm_APSCounting893_Main_initial_tuple_resultant_recovery
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma degree_indexed_resultant_recovery_proof
    (d : ℕ → ℕ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hDegree : ∀ i,i ≤ N → 0 < d i)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (d i.val))
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
      (1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C ((∏ k∈degreeInitialSet d i.val,
          ∑ a : Fin (j+1),MvPolynomial.C (k^a.val)*MvPolynomial.X a))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
    let M : ℕ:=∑ i : Fin (N+1),∏ k∈Finset.univ.erase i,d k.val
    ∃ lift : (j : ℕ) → Fin (∏ i : Fin j,d i.val) → Fin j → PowerSeries ℚ,
      (∀ j t,
        (∀ i,PowerSeries.constantCoeff (lift j t i)=
          initialRootCoordinates (fun k=>((degreeOffset d k.val+
            ((finPiFinEquiv (n:=fun a : Fin j=>d a.val)).symm t k).val+1 : ℕ) : ℚ)) i) ∧
        ∀ i : Fin j,MvPolynomial.aeval (Fin.lastCases 1 (lift j t)) (H j i.castSucc)=0) ∧
      (∀ j,Function.Injective (lift j)) ∧
      homogeneousResultant (fun i : Fin (N+1)=>d i.val) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
              (∏ k∈Finset.range N,d (k+1))*
            ∏ j∈Finset.range N,
              (∏ t : Fin (∏ i : Fin (j+1),d i.val),MvPolynomial.eval
                (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (lift (j+1) t i)))
                (H (j+1) (Fin.last (j+1))))^
                  (∏ k∈Finset.Ico (j+2) (N+1),d k) :
                    Polynomial ℚ) : PowerSeries ℚ)) := by
  classical
  dsimp only
  let A : ℕ → Finset ℚ:=degreeInitialSet d
  have hProps:=degree_initial_sets_properties d
  have hCard : ∀ i,(A i).card=d i:=hProps.1
  have hA : ∀ i k,i≠k → Disjoint (A i) (A k):=hProps.2.1
  have hPositive : ∀ i,i ≤ N → 0 < (A i).card := by
    intro i hi
    rw [hCard]
    exact hDegree i hi
  have hHomogeneous : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (A i.val).card := by
    intro j hj i
    rw [hCard]
    exact hF j hj i
  obtain ⟨oldLift,hOld,hInject,hResult⟩:=
    initial_tuple_resultant_recovery A N F hA hPositive hHomogeneous hRestrict
  have hTuples (j : ℕ):=degree_initial_tuple_product d j
  choose E hE hProduct using hTuples
  let lift (j : ℕ) (t : Fin (∏ i : Fin j,d i.val)):=oldLift j (E j t)
  refine ⟨lift,?_,?_,?_⟩
  · intro j t
    obtain ⟨hConst,hRoot⟩:=hOld j (E j t)
    refine ⟨?_,hRoot⟩
    have hCoordinates : (fun k : Fin j=>((E j t k : degreeInitialSet d k.val) : ℚ))=
        (fun k=>((degreeOffset d k.val+
          ((finPiFinEquiv (n:=fun a : Fin j=>d a.val)).symm t k).val+1 : ℕ) : ℚ)) := by
      funext k
      exact hE j t k
    intro i
    rw [hCoordinates] at hConst
    exact hConst i
  · intro j
    exact (hInject j).comp (E j).injective
  · let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
      (1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C ((∏ k∈A i.val,
          ∑ a : Fin (j+1),MvPolynomial.C (k^a.val)*MvPolynomial.X a))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
    let M : ℕ:=∑ i : Fin (N+1),∏ k∈Finset.univ.erase i,d k.val
    have hProducts (j : ℕ) :
        (∏ c : ((i : Fin (j+1)) → A i.val),MvPolynomial.eval
          (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (oldLift (j+1) c i)))
          (H (j+1) (Fin.last (j+1))))=
        ∏ t : Fin (∏ i : Fin (j+1),d i.val),MvPolynomial.eval
          (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (lift (j+1) t i)))
          (H (j+1) (Fin.last (j+1))) :=
      hProduct (j+1) _
    simp only [hCard] at hResult
    change homogeneousResultant (fun i : Fin (N+1)=>d i.val) (F N)=
      Polynomial.eval 1 (PowerSeries.trunc (M+1)
        (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
            (∏ k∈Finset.range N,d (k+1))*
          ∏ j∈Finset.range N,
            (∏ c : ((i : Fin (j+1)) → A i.val),MvPolynomial.eval
              (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (oldLift (j+1) c i)))
              (H (j+1) (Fin.last (j+1))))^
                (∏ k∈Finset.Ico (j+2) (N+1),d k) : Polynomial ℚ) : PowerSeries ℚ)) at hResult
    simp_rw [hProducts] at hResult
    exact hResult
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution
    (d : ℕ → ℕ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hDegree : ∀ i,i ≤ N → 0 < d i)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (d i.val))
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) (Polynomial ℚ):=fun j i=>
      (1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C ((∏ k∈degreeInitialSet d i.val,
          ∑ a : Fin (j+1),MvPolynomial.C (k^a.val)*MvPolynomial.X a))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i)
    let M : ℕ:=∑ i : Fin (N+1),∏ k∈Finset.univ.erase i,d k.val
    ∃ lift : (j : ℕ) → Fin (∏ i : Fin j,d i.val) → Fin j → PowerSeries ℚ,
      (∀ j t,
        (∀ i,PowerSeries.constantCoeff (lift j t i)=
          initialRootCoordinates (fun k=>((degreeOffset d k.val+
            ((finPiFinEquiv (n:=fun a : Fin j=>d a.val)).symm t k).val+1 : ℕ) : ℚ)) i) ∧
        ∀ i : Fin j,MvPolynomial.aeval (Fin.lastCases 1 (lift j t)) (H j i.castSucc)=0) ∧
      (∀ j,Function.Injective (lift j)) ∧
      homogeneousResultant (fun i : Fin (N+1)=>d i.val) (F N)=
        Polynomial.eval 1 (PowerSeries.trunc (M+1)
          (((MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
              (∏ k∈Finset.range N,d (k+1))*
            ∏ j∈Finset.range N,
              (∏ t : Fin (∏ i : Fin (j+1),d i.val),MvPolynomial.eval
                (Fin.lastCases 1 (fun i=>PowerSeries.trunc (M+1) (lift (j+1) t i)))
                (H (j+1) (Fin.last (j+1))))^
                  (∏ k∈Finset.Ico (j+2) (N+1),d k) :
                    Polynomial ℚ) : PowerSeries ℚ)) := by
  exact degree_indexed_resultant_recovery_proof d N F hDegree hF hRestrict
