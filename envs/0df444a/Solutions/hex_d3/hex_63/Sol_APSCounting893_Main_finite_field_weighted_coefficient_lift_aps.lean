-- Prove2me | solution 1 for APSCounting893.Main.finite_field_weighted_coefficient_lift_aps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T18:02:10.48653+00:00
-- url     : https://prove2.me/submissions/3de5c0b3-141b-4a81-b4ec-838e0480ea5a

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
import Theorems.hex_c8.hex_db.Thm_APSCounting893_Main_characteristic_free_weighted_parameter_specialization
import Theorems.hex_58.hex_7c.Thm_APSCounting893_Main_finite_field_lift_circuit_evaluation
import Theorems.hex_22.hex_25.Thm_APSCounting893_Main_finite_field_scalar_under_root_embedding
import Theorems.hex_02.hex_26.Thm_APSCounting893_Main_origin_relations_descent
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
namespace APSCounting893.Main.CharacteristicFree
variable {K : Type} [Field K]
lemma hasAPS_output_cast {n q m : ℕ} (F : PolynomialMap K n q) (h : q=m) :
    (0 : Affine K m)∈imageClosure (fun i : Fin m => F (Fin.cast h.symm i)) ↔
      (0 : Affine K q)∈imageClosure F := by
  subst m
  rfl
lemma specialize_parameter_evaluation {n m : ℕ} (F : PolynomialMap K n m)
    (j : Fin n) (β : K) (y : Fin n → K) :
    evaluate (specializeParameterMap F j β) y=evaluate F (Function.update y j β) := by
  classical
  funext k
  change MvPolynomial.eval₂ (RingHom.id K) y
    (MvPolynomial.eval₂Hom MvPolynomial.C (Function.update MvPolynomial.X j (MvPolynomial.C β)) (F k))=_
  rw [eval_polynomial_substitution]
  have hAssignment :
      (fun i => MvPolynomial.eval₂ (RingHom.id K) y
        (Function.update (MvPolynomial.X : Fin n → Polynomials K n) j (MvPolynomial.C β) i))=
      Function.update y j β := by
    funext i
    by_cases hi : i=j
    · subst i
      simp
    · simp [hi,Ne.symm hi]
  rw [hAssignment]
  rfl
lemma hasAPS_parameter_slice_iff {n m : ℕ} (F : PolynomialMap K (n+1) m)
    (G : PolynomialMap K n m) (β : K)
    (hSlice : ∀ y : Fin (n+1) → K,y (Fin.last n)=β →
      evaluate F y=evaluate G (fun i => y i.castSucc)) :
    (0 : Affine K m)∈imageClosure (specializeParameterMap F (Fin.last n) β) ↔
      (0 : Affine K m)∈imageClosure G := by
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
      refine ⟨Fin.snoc (α:=fun _ : Fin (n+1) => K) x β,?_⟩
      rw [specialize_parameter_evaluation]
      have hUpdate : Function.update (Fin.snoc (α:=fun _ : Fin (n+1) => K) x β) (Fin.last n) β=Fin.snoc (α:=fun _ : Fin (n+1) => K) x β := by
        apply Function.update_eq_self_iff.mpr
        simp
      rw [hUpdate,hSlice _ (by simp)]
      congr 1
      funext i
      simp
  unfold imageClosure
  rw [hRange]
end APSCounting893.Main.CharacteristicFree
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
lemma finite_field_specialized_lift_aps_proof
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    (K : Type) [Field K] [IsAlgClosed K]
    (φ : (CoefficientPresentation.finite p hp f hf).Field →+* K)
    (γ : (CoefficientPresentation.finite p hp g hg).Field →+* K)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit (.finite p hp f hf) C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True) :
    (0 : Affine K (coefficientLiftCircuit C).outputs.length)∈imageClosure
      (specializeParameterMap
        (fun k => MvPolynomial.map γ
          (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) k))
        (Fin.last n) (φ (CoefficientPresentation.finite p hp f hf).generator)) ↔
      PolynomialAPS (.finite p hp f hf) (circuitPolynomials (.finite p hp f hf) C) := by

  obtain ⟨hLift,hLiftNoDiv,hCount,hEval⟩ :=
    finite_field_lift_circuit_evaluation p hp f g hf hg K φ γ C hValid (by
      intro g hg
      have h := hNoDiv g hg
      cases g <;> first | trivial | exact h)
  let β := φ (CoefficientPresentation.finite p hp f hf).generator
  let F : PolynomialMap K (n+1) (coefficientLiftCircuit C).outputs.length :=
    fun k => MvPolynomial.map γ
      (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) k)
  let G : PolynomialMap K n C.outputs.length :=
    fun k => MvPolynomial.map φ (circuitPolynomials (.finite p hp f hf) C k)
  let H : PolynomialMap K (n+1) C.outputs.length :=
    fun k => F (Fin.cast hCount.symm k)
  have hSlice : ∀ y : Fin (n+1) → K,y (Fin.last n)=β →
      evaluate H y=evaluate G (fun i => y i.castSucc) := by
    intro y hLast
    funext k
    change MvPolynomial.eval y (MvPolynomial.map γ
      (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) (Fin.cast hCount.symm k)))=
      MvPolynomial.eval (fun i => y i.castSucc)
        (MvPolynomial.map φ (circuitPolynomials (.finite p hp f hf) C k))
    rw [MvPolynomial.eval_map,MvPolynomial.eval_map]
    exact hEval y hLast k
  have hSpecialized := CharacteristicFree.hasAPS_parameter_slice_iff H G β hSlice
  have hReindex := CharacteristicFree.hasAPS_output_cast (specializeParameterMap F (Fin.last n) β) hCount
  have hBase := polynomial_aps_iff_over_embedding_proof (.finite p hp f hf) φ
    (circuitPolynomials (.finite p hp f hf) C)
  exact hReindex.symm.trans (hSpecialized.trans hBase.symm)
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_field_weighted_coefficient_lift_aps_proof
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    (K : Type) [Field K] [IsAlgClosed K] (σ : ZMod p →+* K)
    (γ : (CoefficientPresentation.finite p hp g hg).Field →+* K)
    {n : ℕ} (C : ArithmeticCircuit n) (hValid : ValidCircuit (.finite p hp f hf) C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True)
    (D : ℕ)
    (hDegree : ∀ k,(MvPolynomial.map γ
      (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) k)).totalDegree≤D) :
    (0 : Affine K ((coefficientLiftCircuit C).outputs.length+(1+(n+1))))∈imageClosure
      (weightedParameterSystem
        (fun k => MvPolynomial.map γ
          (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) k))
        (f.map σ) (Fin.last n) D) ↔
      PolynomialAPS (.finite p hp f hf) (circuitPolynomials (.finite p hp f hf) C) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let F : PolynomialMap K (n+1) (coefficientLiftCircuit C).outputs.length :=
    fun k => MvPolynomial.map γ
      (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) k)
  have hDegreeF : 0<(f.map σ).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective σ.injective]
    exact Irreducible.natDegree_pos hf
  have hWeighted := characteristic_free_weighted_parameter_specialization K F (f.map σ)
    (Fin.last n) D hDegreeF hDegree
  apply hWeighted.trans
  constructor
  · rintro ⟨β,hRoot,hAPS⟩
    have hRootF : f.eval₂ σ β=0 := by
      simpa only [Polynomial.eval_map] using hRoot
    obtain ⟨φ,hInjective,hGenerator,hScalars⟩ :=
      finite_field_scalar_under_root_embedding p hp f hf K σ β hRootF
    have hSpecial := finite_field_specialized_lift_aps_proof p hp f g hf hg K φ γ C hValid (by
      intro gate hgate
      have h := hNoDiv gate hgate
      cases gate <;> first | trivial | exact h)
    rw [hGenerator] at hSpecial
    exact hSpecial.mp hAPS
  · intro hAPS
    obtain ⟨β,hRoot⟩ := IsAlgClosed.exists_root (f.map σ)
      (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hDegreeF))
    have hRootF : f.eval₂ σ β=0 := by
      simpa only [Polynomial.IsRoot,Polynomial.eval_map] using hRoot
    obtain ⟨φ,hInjective,hGenerator,hScalars⟩ :=
      finite_field_scalar_under_root_embedding p hp f hf K σ β hRootF
    refine ⟨β,hRoot,?_⟩
    have hSpecial := finite_field_specialized_lift_aps_proof p hp f g hf hg K φ γ C hValid (by
      intro gate hgate
      have h := hNoDiv gate hgate
      cases gate <;> first | trivial | exact h)
    rw [hGenerator] at hSpecial
    exact hSpecial.mpr hAPS
end APSCounting893.Main
end Component_4

open APSCounting893.Main
theorem solution
    (p : ℕ) (hp : p.Prime) (f g : Polynomial (ZMod p)) (hf : Irreducible f) (hg : Irreducible g)
    (K : Type) [Field K] [IsAlgClosed K] (σ : ZMod p →+* K)
    (γ : (CoefficientPresentation.finite p hp g hg).Field →+* K)
    {n : ℕ} (C : ArithmeticCircuit n) (hValid : ValidCircuit (.finite p hp f hf) C)
    (hNoDiv : ∀ gate∈C.gates,match gate with | .div _ _ => False | _ => True)
    (D : ℕ)
    (hDegree : ∀ k,(MvPolynomial.map γ
      (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) k)).totalDegree≤D) :
    (0 : Affine K ((coefficientLiftCircuit C).outputs.length+(1+(n+1))))∈imageClosure
      (weightedParameterSystem
        (fun k => MvPolynomial.map γ
          (circuitPolynomials (.finite p hp g hg) (coefficientLiftCircuit C) k))
        (f.map σ) (Fin.last n) D) ↔
      PolynomialAPS (.finite p hp f hf) (circuitPolynomials (.finite p hp f hf) C) := by
  exact APSCounting893.Main.finite_field_weighted_coefficient_lift_aps_proof p hp f g hf hg K σ γ C hValid hNoDiv D hDegree
