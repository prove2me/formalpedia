-- Prove2me | solution 1 for APSCounting893.Main.actual_initial_homotopy_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:31:17.427635+00:00
-- url     : https://prove2.me/submissions/9ba01674-2edc-4051-a517-ea08d3b54119

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Theorems.hex_5c.hex_74.Thm_APSCounting893_Main_compatible_resultant_product
import Theorems.hex_d2.hex_43.Thm_APSCounting893_Main_initial_homogeneous_homotopy_roots
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_homotopy_homogeneous {R σ : Type} [CommRing R]
    (G F : MvPolynomial σ R) (d : ℕ)
    (hG : G.IsHomogeneous d) (hF : F.IsHomogeneous d) :
    ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C G+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C F).IsHomogeneous d := by
  have hOne : (1-MvPolynomial.C (Polynomial.X : Polynomial R) : MvPolynomial σ (Polynomial R))=
      MvPolynomial.C (1-Polynomial.X) := by simp
  rw [hOne]
  exact ((hG.map Polynomial.C).C_mul _).add ((hF.map Polynomial.C).C_mul _)
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma actual_initial_homotopy_product_proof
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : PowerSeries ℚ →+* K) (hf : Function.Injective f)
    (A : ℕ → Finset ℚ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (hDegree : ∀ i,i ≤ N → 0 < (A i).card)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (A i.val).card)
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) K:=fun j i=>
      MvPolynomial.map (f.comp (algebraMap (Polynomial ℚ) (PowerSeries ℚ)))
        ((1-MvPolynomial.C Polynomial.X)*
          MvPolynomial.map Polynomial.C (initialHomogeneousPolynomial j (A i.val))+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i))
    ∃ P : (j : ℕ) → Finset (Fin (j+1) → K),
      (∀ j,(P j).card=∏ i : Fin j,(A i.val).card) ∧
      (∀ j,∀ p∈P j,p (Fin.last j)=1 ∧
        ∀ i : Fin j,MvPolynomial.eval p (H j i.castSucc)=0) ∧
      homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (H N)=
        (MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
          (∏ k∈Finset.range N,(A (k+1)).card)*
        ∏ j∈Finset.range N,
          (∏ p∈P (j+1),MvPolynomial.eval p (H (j+1) (Fin.last (j+1))))^
            (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) := by
  classical
  let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) K:=fun j i=>
    MvPolynomial.map (f.comp (algebraMap (Polynomial ℚ) (PowerSeries ℚ)))
      ((1-MvPolynomial.C Polynomial.X)*
        MvPolynomial.map Polynomial.C (initialHomogeneousPolynomial j (A i.val))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i))
  have hExists (j : ℕ) :
      ∃ P : Finset (Fin (j+1) → K),
        P.card=(∏ i : Fin j,(A i.val).card) ∧
        ∀ p∈P,p (Fin.last j)=1 ∧ ∀ i : Fin j,MvPolynomial.eval p (H j i.castSucc)=0 := by
    apply initial_homogeneous_homotopy_roots f hf (fun i : Fin j=>A i.val)
      (fun i k hik=>hA i.val k.val (fun he=>hik (Fin.ext he)))
      (fun i : Fin j=>F j i.castSucc)
  choose P hCard hRoots using hExists
  refine ⟨P,hCard,hRoots,?_⟩
  apply compatible_resultant_product (fun i=>(A i).card) N H P hDegree
  · intro j hj i
    exact (polynomial_homotopy_homogeneous _ _ _
      (initialHomogeneousPolynomial_homogeneous j (A i.val)) (hF j hj i)).map _
  · intro j hj i
    change MvPolynomial.killCompl (Fin.castSucc_injective (j+1))
      (MvPolynomial.map _ _)=MvPolynomial.map _ _
    rw [MvPolynomial.killCompl_map]
    congr 1
    simp only [map_add,map_mul,map_sub,map_one,MvPolynomial.killCompl_C,
      MvPolynomial.killCompl_map,initialHomogeneousPolynomial_restrict,hRestrict j hj i,
      Fin.val_castSucc]
  · intro j hj
    exact hCard (j+1)
  · intro j hj
    exact hRoots (j+1)
end APSCounting893.Main
end Component_2

open APSCounting893.Main
theorem solution
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (f : PowerSeries ℚ →+* K) (hf : Function.Injective f)
    (A : ℕ → Finset ℚ) (N : ℕ)
    (F : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j))
    (hDegree : ∀ i,i ≤ N → 0 < (A i).card)
    (hF : ∀ j,j ≤ N → ∀ i,(F j i).IsHomogeneous (A i.val).card)
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (F (j+1) i.castSucc)=F j i) :
    let H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) K:=fun j i=>
      MvPolynomial.map (f.comp (algebraMap (Polynomial ℚ) (PowerSeries ℚ)))
        ((1-MvPolynomial.C Polynomial.X)*
          MvPolynomial.map Polynomial.C ((∏ k∈A i.val,∑ a : Fin (j+1),MvPolynomial.C (k^a.val)*MvPolynomial.X a))+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (F j i))
    ∃ P : (j : ℕ) → Finset (Fin (j+1) → K),
      (∀ j,(P j).card=∏ i : Fin j,(A i.val).card) ∧
      (∀ j,∀ p∈P j,p (Fin.last j)=1 ∧
        ∀ i : Fin j,MvPolynomial.eval p (H j i.castSucc)=0) ∧
      homogeneousResultant (fun i : Fin (N+1)=>(A i.val).card) (H N)=
        (MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^
          (∏ k∈Finset.range N,(A (k+1)).card)*
        ∏ j∈Finset.range N,
          (∏ p∈P (j+1),MvPolynomial.eval p (H (j+1) (Fin.last (j+1))))^
            (∏ k∈Finset.Ico (j+2) (N+1),(A k).card) := by
  exact actual_initial_homotopy_product_proof f hf A N F hA hDegree hF hRestrict
