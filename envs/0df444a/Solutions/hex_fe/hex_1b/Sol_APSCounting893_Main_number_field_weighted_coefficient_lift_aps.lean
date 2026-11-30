-- Prove2me | solution 1 for APSCounting893.Main.number_field_weighted_coefficient_lift_aps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:45:44.882162+00:00
-- url     : https://prove2.me/submissions/15dc3b66-1b56-4562-8a7a-7a392f40c013

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
import Theorems.hex_9b.hex_62.Thm_APSCounting893_Main_number_field_lift_circuit_evaluation
import Theorems.hex_02.hex_26.Thm_APSCounting893_Main_origin_relations_descent
import Theorems.hex_ea.hex_40.Thm_APSCounting893_Main_weighted_parameter_specialization
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma eval_polynomial_substitution {R K : Type} [CommRing R] [CommRing K]
    (ρ : R →+* K) {n r : ℕ} (U : Fin n → MvPolynomial (Fin r) R)
    (y : Fin r → K) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.eval₂ ρ y (MvPolynomial.eval₂Hom MvPolynomial.C U p)=
      MvPolynomial.eval₂ ρ (fun i => MvPolynomial.eval₂ ρ y (U i)) p := by
  have hCoeff : (MvPolynomial.eval₂Hom ρ y).comp
      (MvPolynomial.C : R →+* MvPolynomial (Fin r) R)=ρ := by
    ext a
    simp
  change (MvPolynomial.eval₂Hom ρ y) (MvPolynomial.eval₂Hom MvPolynomial.C U p)=_
  rw [MvPolynomial.map_eval₂Hom,hCoeff]
  rfl
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma hasAPS_output_cast {n q m : ℕ} (F : PolynomialMap ℂ n q) (h : q=m) :
    hasAPS (fun i : Fin m => F (Fin.cast h.symm i)) ↔ hasAPS F := by
  subst m
  rfl
lemma specialize_parameter_evaluation {n m : ℕ} (F : PolynomialMap ℂ n m)
    (j : Fin n) (β : ℂ) (y : Fin n → ℂ) :
    evaluate (specializeParameterMap F j β) y=evaluate F (Function.update y j β) := by
  classical
  funext k
  change MvPolynomial.eval₂ (RingHom.id ℂ) y
    (MvPolynomial.eval₂Hom MvPolynomial.C (Function.update MvPolynomial.X j (MvPolynomial.C β)) (F k))=_
  rw [eval_polynomial_substitution]
  have hAssignment :
      (fun i => MvPolynomial.eval₂ (RingHom.id ℂ) y
        (Function.update (MvPolynomial.X : Fin n → Polynomials ℂ n) j (MvPolynomial.C β) i))=
      Function.update y j β := by
    funext i
    by_cases hi : i=j
    · subst i
      simp
    · simp [hi,Ne.symm hi]
  rw [hAssignment]
  rfl
lemma hasAPS_parameter_slice_iff {n m : ℕ} (F : PolynomialMap ℂ (n+1) m)
    (G : PolynomialMap ℂ n m) (β : ℂ)
    (hSlice : ∀ y : Fin (n+1) → ℂ,y (Fin.last n)=β →
      evaluate F y=evaluate G (fun i => y i.castSucc)) :
    hasAPS (specializeParameterMap F (Fin.last n) β) ↔ hasAPS G := by
  classical
  have hRange : Set.range (evaluate (specializeParameterMap F (Fin.last n) β))=
      Set.range (evaluate G) := by
    ext v
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨fun i => (Function.update y (Fin.last n) β) i.castSucc,?_⟩
      rw [specialize_parameter_evaluation]
      exact (hSlice _ (Function.update_self ..)).symm
    · rintro ⟨x,rfl⟩
      refine ⟨Fin.snoc (α:=fun _ : Fin (n+1) => ℂ) x β,?_⟩
      rw [specialize_parameter_evaluation]
      have hUpdate : Function.update (Fin.snoc (α:=fun _ : Fin (n+1) => ℂ) x β) (Fin.last n) β=Fin.snoc (α:=fun _ : Fin (n+1) => ℂ) x β := by
        apply Function.update_eq_self_iff.mpr
        simp
      rw [hUpdate,hSlice _ (by simp)]
      congr 1
      funext i
      simp
  unfold hasAPS imageClosure
  rw [hRange]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma polynomial_aps_iff_over_embedding_proof
    (P : CoefficientPresentation) {E : Type} [Field E] [Infinite E]
    (φ : P.Field →+* E) {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) P.Field) :
    PolynomialAPS P F ↔
      (0 : Affine E m) ∈ imageClosure (fun i => MvPolynomial.map φ (F i)) := by
  letI : Algebra P.Field E := φ.toAlgebra
  have hE := origin_relations_descent (E:=E) F
  have hAlg := origin_relations_descent (E:=AlgebraicClosure P.Field) F
  have hModel : PolynomialAPS P F ↔
      (0 : Affine (AlgebraicClosure P.Field) m) ∈ imageClosure
        (fun i => MvPolynomial.map (algebraMap P.Field (AlgebraicClosure P.Field)) (F i)) := by
    change (0 : Affine (AlgebraicClosure P.Field) m) ∈ RSCapacity.zClosure
      (Set.range (fun x i => MvPolynomial.eval₂ (algebraMap P.Field (AlgebraicClosure P.Field)) x (F i))) ↔
      (0 : Affine (AlgebraicClosure P.Field) m) ∈ imageClosure _
    have he : evaluate (fun i => MvPolynomial.map (algebraMap P.Field (AlgebraicClosure P.Field)) (F i))=
        (fun x i => MvPolynomial.eval₂ (algebraMap P.Field (AlgebraicClosure P.Field)) x (F i)) := by
      funext x i
      exact MvPolynomial.eval_map _ _ _
    rw [imageClosure,he]
  exact hModel.trans (hAlg.trans hE.symm)
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma number_field_specialized_lift_aps_proof
    (f : Polynomial ℚ) (hf : Irreducible f)
    (β : ℂ) (hβ : f.eval₂ (algebraMap ℚ ℂ) β=0)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.number f hf) C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    hasAPS (specializeParameterMap
      (fun k => MvPolynomial.map (algebraMap ℚ ℂ)
        (circuitPolynomials .rational (coefficientLiftCircuit C) k))
      (Fin.last n) β) ↔
      PolynomialAPS (.number f hf) (circuitPolynomials (.number f hf) C) := by
  obtain ⟨hLift,hLiftNoDiv,φ,hInjective,hCount,hEval⟩ :=
    number_field_lift_circuit_evaluation f hf β hβ C hValid (by
      intro g hg
      have h := hNoDiv g hg
      cases g <;> first | trivial | exact h)
  let F : PolynomialMap ℂ (n+1) (coefficientLiftCircuit C).outputs.length :=
    fun k => MvPolynomial.map (algebraMap ℚ ℂ)
      (circuitPolynomials .rational (coefficientLiftCircuit C) k)
  let G : PolynomialMap ℂ n C.outputs.length :=
    fun k => MvPolynomial.map φ (circuitPolynomials (.number f hf) C k)
  let H : PolynomialMap ℂ (n+1) C.outputs.length :=
    fun k => F (Fin.cast hCount.symm k)
  have hSlice : ∀ y : Fin (n+1) → ℂ,y (Fin.last n)=β →
      evaluate H y=evaluate G (fun i => y i.castSucc) := by
    intro y hLast
    funext k
    change MvPolynomial.eval y (MvPolynomial.map (algebraMap ℚ ℂ)
      (circuitPolynomials .rational (coefficientLiftCircuit C) (Fin.cast hCount.symm k)))=
      MvPolynomial.eval (fun i => y i.castSucc)
        (MvPolynomial.map φ (circuitPolynomials (.number f hf) C k))
    rw [MvPolynomial.eval_map,MvPolynomial.eval_map]
    exact hEval y hLast k
  have hSpecialized := hasAPS_parameter_slice_iff H G β hSlice
  have hReindex := hasAPS_output_cast (specializeParameterMap F (Fin.last n) β) hCount
  have hBase := polynomial_aps_iff_over_embedding_proof (.number f hf) φ
    (circuitPolynomials (.number f hf) C)
  exact hReindex.symm.trans (hSpecialized.trans hBase.symm)
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma map_polynomial_parameter {K E : Type} [Field K] [Field E]
    (ρ : K →+* E) {n : ℕ} (g : Polynomial K) (j : Fin n) :
    MvPolynomial.map ρ (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X j) g)=
      Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X j) (g.map ρ) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add,Polynomial.map_add,map_add,hp,hq]
  | monomial k a =>
    simp [Polynomial.eval₂_monomial,Polynomial.map_monomial]
lemma weighted_parameter_base_change {K E : Type} [Field K] [Field E]
    (ρ : K →+* E) {n m : ℕ} (F : PolynomialMap K n m)
    (g : Polynomial K) (j : Fin n) (D : ℕ) :
    (fun k => MvPolynomial.map ρ (weightedParameterSystem F g j D k))=
      weightedParameterSystem (fun k => MvPolynomial.map ρ (F k)) (g.map ρ) j D := by
  funext k
  have hDegree : (g.map ρ).natDegree=g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective ρ.injective g
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [weightedParameterSystem,Fin.addCases_left]
  · refine Fin.addCases (fun k => ?_) (fun i => ?_) k
    · simp only [weightedParameterSystem,Fin.addCases_right,Fin.addCases_left,
        map_polynomial_parameter]
    · simp only [weightedParameterSystem,Fin.addCases_right,map_mul,map_pow,
        MvPolynomial.map_X,map_polynomial_parameter,hDegree]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma number_field_weighted_coefficient_lift_aps_proof
    (f : Polynomial ℚ) (hf : Irreducible f) {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.number f hf) C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (D : ℕ)
    (hDegree : ∀ k,(circuitPolynomials .rational (coefficientLiftCircuit C) k).totalDegree≤D) :
    PolynomialAPS .rational (weightedParameterSystem (K:=ℚ)
      (fun k => circuitPolynomials .rational (coefficientLiftCircuit C) k) f (Fin.last n) D) ↔
      PolynomialAPS (.number f hf) (circuitPolynomials (.number f hf) C) := by
  let F : PolynomialMap ℚ (n+1) (coefficientLiftCircuit C).outputs.length :=
    fun k => circuitPolynomials .rational (coefficientLiftCircuit C) k
  let ρ := algebraMap ℚ ℂ
  let G := f.map ρ
  have hNatDegree : G.natDegree=f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective ρ.injective f
  have hDegreeG : 0 < G.natDegree := hNatDegree.symm ▸ hf.natDegree_pos
  have hDegreeF : ∀ k,(MvPolynomial.map ρ (F k)).totalDegree≤D := by
    intro k
    have hMap : (MvPolynomial.map ρ (F k)).totalDegree≤(F k).totalDegree := by
      classical
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro e he
      exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset ρ (F k) he)
    exact hMap.trans (hDegree k)
  have hMapped := weighted_parameter_base_change ρ F f (Fin.last n) D
  have hComplex : hasAPS (fun k => MvPolynomial.map ρ
      (weightedParameterSystem F f (Fin.last n) D k)) ↔
      ∃ β : ℂ,G.eval β=0 ∧ hasAPS
        (specializeParameterMap (fun k => MvPolynomial.map ρ (F k)) (Fin.last n) β) := by
    rw [hMapped]
    exact weighted_parameter_specialization _ G (Fin.last n) D hDegreeG hDegreeF
  have hBridge := polynomial_aps_iff_over_embedding_proof .rational ρ (weightedParameterSystem F f (Fin.last n) D)
  apply hBridge.trans (hComplex.trans ?_)
  constructor
  · rintro ⟨β,hβ,hAPS⟩
    have hRoot : f.eval₂ (algebraMap ℚ ℂ) β=0 := by
      simpa only [Polynomial.IsRoot,G,ρ,Polynomial.eval_map] using hβ
    exact (number_field_specialized_lift_aps_proof f hf β hRoot C hValid (by
      intro g hg
      have h := hNoDiv g hg
      cases g <;> first | trivial | exact h)).mp hAPS
  · intro hAPS
    obtain ⟨β,hβ⟩ := IsAlgClosed.exists_root G (Polynomial.degree_ne_of_natDegree_ne hDegreeG.ne')
    refine ⟨β,hβ,?_⟩
    have hRoot : f.eval₂ (algebraMap ℚ ℂ) β=0 := by
      simpa only [Polynomial.IsRoot,G,ρ,Polynomial.eval_map] using hβ
    exact (number_field_specialized_lift_aps_proof f hf β hRoot C hValid (by
      intro g hg
      have h := hNoDiv g hg
      cases g <;> first | trivial | exact h)).mpr hAPS
end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution
    (f : Polynomial ℚ) (hf : Irreducible f) {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.number f hf) C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (D : ℕ)
    (hDegree : ∀ k,(circuitPolynomials .rational (coefficientLiftCircuit C) k).totalDegree≤D) :
    PolynomialAPS .rational (weightedParameterSystem (K:=ℚ)
      (fun k => circuitPolynomials .rational (coefficientLiftCircuit C) k) f (Fin.last n) D) ↔
      PolynomialAPS (.number f hf) (circuitPolynomials (.number f hf) C) := by
  exact APSCounting893.Main.number_field_weighted_coefficient_lift_aps_proof f hf C hValid hNoDiv D hDegree
