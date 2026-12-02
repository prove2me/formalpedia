-- Prove2me | solution 1 for APSCounting893.Main.uniform_parametric_prime_circuit_aps_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T13:17:30.109155+00:00
-- url     : https://prove2.me/submissions/0d23d901-43a9-45c2-af93-86da5b6de3d8

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_b0.hex_68.Def_APSCounting893_Main_FiniteFieldReductionCircuit
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_50.hex_99.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Deterministic
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_22.hex_a6.Def_Cslib_254e30e_Computability_Machines_Turing_MultiTape_Deterministic
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic
import Theorems.hex_a5.hex_85.Thm_APSCounting893_Main_circuit_formal_degree_metadata
import Theorems.hex_39.hex_44.Thm_APSCounting893_Main_native_sampled_circuit_input_data
import Theorems.hex_53.hex_13.Thm_APSCounting893_Main_parametric_auxiliary_resultant_aps_criterion
import Theorems.hex_be.hex_d0.Thm_APSCounting893_Main_parametric_circuit_resultant_trailing_test_in_ch
import Theorems.hex_69.hex_15.Thm_APSCounting893_Main_prime_field_division_free_integer_lift
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma countable_polynomial_coefficients (K : Type) [Semiring K] [Countable K] : Countable (Polynomial K) :=
  ((AddMonoidAlgebra.coeffEquiv : AddMonoidAlgebra K ℕ ≃ (ℕ →₀ K)).injective.comp
    Polynomial.toFinsupp_injective).countable
lemma countable_adjoined_root (K : Type) [CommRing K] [Countable K] (f : Polynomial K) : Countable (AdjoinRoot f) := by
  letI := countable_polynomial_coefficients K
  exact (AdjoinRoot.mk_surjective (g:=f)).countable
lemma coefficient_presentation_countable (P : CoefficientPresentation) : Countable P.Field := by
  cases P with
  | rational => change Countable ℚ; infer_instance
  | number f hf => exact countable_adjoined_root ℚ _
  | finite p hp f hf =>
      letI : NeZero p := ⟨hp.ne_zero⟩
      exact countable_adjoined_root (ZMod p) _
lemma coefficient_presentation_parameter_fraction_countable (P : CoefficientPresentation) :
    Countable (FractionRing (Polynomial P.Field)) := by
  letI := coefficient_presentation_countable P
  letI := countable_polynomial_coefficients P.Field
  exact (IsLocalization.mk'_surjective (S:=FractionRing (Polynomial P.Field))
    (nonZeroDivisors (Polynomial P.Field))).countable
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def polynomialGateValue (P : CoefficientPresentation) {n : ℕ}
    (prior : List (MvPolynomial (Fin n) P.Field)) : ArithmeticGate n → Option (MvPolynomial (Fin n) P.Field)
  | .variable i => some (MvPolynomial.X i)
  | .constant cs => some (MvPolynomial.C (P.scalar cs))
  | .add a b => do return (← prior[a]?) + (← prior[b]?)
  | .sub a b => do return (← prior[a]?) - (← prior[b]?)
  | .mul a b => do return (← prior[a]?) * (← prior[b]?)
  | .div _ _ => none

noncomputable def polynomialCircuitStep (P : CoefficientPresentation) {n : ℕ}
    (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n) :
    Option (List (MvPolynomial (Fin n) P.Field)) := do
  let prior ← acc
  let value ← polynomialGateValue P prior g
  return prior ++ [value]

noncomputable def polynomialCircuitValues (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  C.gates.foldl (polynomialCircuitStep P) (some [])

lemma polynomialGateValue_fraction {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (hg : match g with | .div _ _ => False | _ => True) :
    gateValue P (prior.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) g =
      (polynomialGateValue P prior g).map (algebraMap _ (CircuitFunctionField P n)) := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_add]
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_sub]
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_mul]
  | div a b => exact hg.elim

lemma polynomialCircuitValues_fraction {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    circuitValues P C = (polynomialCircuitValues P C).map
      (List.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) := by
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  have hstep (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n)
      (hg : match g with | .div _ _ => False | _ => True) :
      (do
        let prior ← acc.map (List.map f)
        let value ← gateValue P prior g
        pure (prior ++ [value])) = (polynomialCircuitStep P acc g).map (List.map f) := by
    cases acc with
    | none => rfl
    | some prior =>
      change (gateValue P (prior.map f) g).bind (fun value => some (prior.map f ++ [value])) = _
      rw [polynomialGateValue_fraction P prior g hg]
      cases hval : polynomialGateValue P prior g <;>
        simp [polynomialCircuitStep,hval,f]
  have hfold (gs : List (ArithmeticGate n))
      (hgs : ∀ g ∈ gs, match g with | .div _ _ => False | _ => True)
      (acc : Option (List (MvPolynomial (Fin n) P.Field))) :
      gs.foldl (fun acc g => do
        let prior ← acc
        let value ← gateValue P prior g
        pure (prior ++ [value])) (acc.map (List.map f)) =
      (gs.foldl (polynomialCircuitStep P) acc).map (List.map f) := by
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,List.foldl_cons,hstep acc g (hgs g (by simp))]
      exact ih (fun g hg => hgs g (by simp [hg])) _
  exact hfold C.gates hdf (some [])

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialGateValue_degree {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (f : MvPolynomial (Fin n) P.Field) (hf : polynomialGateValue P prior g=some f) :
    f.totalDegree ≤ gateFormalDegree (prior.map MvPolynomial.totalDegree) g := by
  cases g with
  | «variable» i =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | «constant» cs =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_add _ _
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_sub _ _
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_mul _ _
  | div a b => simp [polynomialGateValue] at hf

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma list_getD_le_of_forall₂ {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    (xs[i]?).getD 0 ≤ (ys[i]?).getD 0 := by
  induction h generalizing i with
  | nil => simp
  | @cons a b xs ys hab htail ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

lemma gateFormalDegree_mono {n : ℕ} {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys)
    (g : ArithmeticGate n) : gateFormalDegree xs g ≤ gateFormalDegree ys g := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b | sub a b | div a b => exact max_le_max (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)
  | mul a b => exact Nat.add_le_add (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialCircuitFold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (polynomialCircuitStep P) none=none := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gs.foldl (polynomialCircuitStep P) none=none
    exact ih

lemma polynomialCircuitFold_degrees {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n))
    (prior : List (MvPolynomial (Fin n) P.Field)) (ds : List ℕ)
    (hprior : List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) ds)
    (out : List (MvPolynomial (Fin n) P.Field))
    (hout : gs.foldl (polynomialCircuitStep P) (some prior)=some out) :
    List.Forall₂ (· ≤ ·) (out.map MvPolynomial.totalDegree)
      (gs.foldl (fun ds g => ds++[gateFormalDegree ds g]) ds) := by
  induction gs generalizing prior ds with
  | nil =>
    have heq : prior=out := Option.some.inj hout
    subst out
    exact hprior
  | cons g gs ih =>
    cases hv : polynomialGateValue P prior g with
    | none =>
      have hs : polynomialCircuitStep P (some prior) g=none := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs,polynomialCircuitFold_none] at hout
      cases hout
    | some v =>
      have hs : polynomialCircuitStep P (some prior) g=some (prior++[v]) := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs] at hout
      rw [List.foldl_cons]
      apply ih (prior++[v]) (ds++[gateFormalDegree ds g]) ?_ hout
      rw [List.map_append]
      apply List.rel_append hprior
      exact .cons ((polynomialGateValue_degree P prior g v hv).trans (gateFormalDegree_mono hprior g)) .nil

lemma polynomialCircuitValues_degrees {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (prior : List (MvPolynomial (Fin n) P.Field)) (hp : polynomialCircuitValues P C=some prior) :
    List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) (formalDegrees C) :=
  polynomialCircuitFold_degrees P C.gates [] [] .nil prior hp

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_eq_of_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (prior : List (MvPolynomial (Fin n) P.Field))
    (hv : circuitValues P C = some (prior.map (algebraMap _ (CircuitFunctionField P n))))
    (j : Fin C.outputs.length) : circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  classical
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  let v := ((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  let p := (prior[C.outputs[j]]?).getD 0
  have hp : f p=v := by
    dsimp only [v,p]
    rw [hv]
    simp only [Option.getD_some,List.getElem?_map]
    cases hh : prior[C.outputs[j]]? <;> simp [f,hh]
  have hex : ∃ p : MvPolynomial (Fin n) P.Field, f p=v := ⟨p,hp⟩
  have hchosen : f (circuitPolynomials P C j)=v := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact (IsFractionRing.injective _ _) (hchosen.trans hp.symm)

lemma polynomialCircuitValues_exists_of_valid_divisionFree {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    ∃ prior : List (MvPolynomial (Fin n) P.Field), polynomialCircuitValues P C=some prior ∧
      ∀ j : Fin C.outputs.length, circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  have hv:=polynomialCircuitValues_fraction P C hdf
  obtain ⟨values,hvalues,_⟩:=hvalid.2
  cases hp : polynomialCircuitValues P C with
  | none => rw [hp,Option.map_none,hvalues] at hv;cases hv
  | some prior =>
    refine ⟨prior,rfl,?_⟩
    have heq : circuitValues P C=some (prior.map (algebraMap _ (CircuitFunctionField P n))) := by
      simpa only [hp,Option.map_some] using hv
    exact circuitPolynomials_eq_of_polynomial_values P C prior heq

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma coefficientMap_totalDegree_le {K L σ : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma divisionFree_circuitPolynomials_totalDegree_le {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) : (circuitPolynomials P C j).totalDegree≤outputFormalDegree C j := by
  obtain ⟨prior,hp,hchosen⟩:=polynomialCircuitValues_exists_of_valid_divisionFree P C hvalid hdf
  rw [hchosen j]
  have hh:=list_getD_le_of_forall₂ (polynomialCircuitValues_degrees P C prior hp) C.outputs[j]
  change _≤((formalDegrees C)[C.outputs[j]]?).getD 0
  cases ha : prior[C.outputs[j]]? <;>
    simpa only [List.getElem?_map,ha,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,MvPolynomial.totalDegree_zero] using hh

lemma ReducedCircuit.output_degree_le (I : ReducedCircuit) (j : Fin (I.n+1)) :
    (I.rawMap.F j).totalDegree ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j)) := by
  have hh:=divisionFree_circuitPolynomials_totalDegree_le .rational I.C I.valid I.divisionFree (Fin.cast I.outputCount.symm j)
  have hm := (coefficientMap_totalDegree_le (algebraMap ℚ ℂ) (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))).trans hh
  change _ ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j))
  exact hm.trans (le_max_right _ _)

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma natList_getD_bound (xs : List ℕ) (M : ℕ) (h : ∀ d ∈ xs,d≤M) (i : ℕ) : (xs[i]?).getD 0≤M := by
  cases hi : xs[i]? with
  | none => simp [hi]
  | some v => simpa only [hi,Option.getD_some] using h v (List.mem_of_getElem? hi)

lemma gateFormalDegree_le_double {n : ℕ} (xs : List ℕ) (M : ℕ) (hM : 1≤M)
    (h : ∀ d ∈ xs,d≤M) (g : ArithmeticGate n) : gateFormalDegree xs g≤2*M := by
  cases g with
  | «variable» i => change 1≤2*M;omega
  | «constant» cs => exact Nat.zero_le _
  | add a b | sub a b | div a b =>
    exact (max_le (natList_getD_bound xs M h a) (natList_getD_bound xs M h b)).trans (by omega)
  | mul a b =>
    have ha:=natList_getD_bound xs M h a
    have hb:=natList_getD_bound xs M h b
    change (xs[a]?).getD 0+(xs[b]?).getD 0≤2*M
    omega

lemma formalDegree_fold_bound {n : ℕ} (gs : List (ArithmeticGate n)) (xs : List ℕ) (M : ℕ)
    (hM : 1≤M) (h : ∀ d ∈ xs,d≤M) :
    ∀ d ∈ gs.foldl (fun xs g => xs++[gateFormalDegree xs g]) xs,d≤2^gs.length*M := by
  induction gs generalizing xs M with
  | nil => simpa using h
  | cons g gs ih =>
    have hnew : ∀ d ∈ xs++[gateFormalDegree xs g],d≤2*M := by
      intro d hd
      rcases List.mem_append.mp hd with hd|hd
      · exact (h d hd).trans (by omega)
      · have heq : d=gateFormalDegree xs g := by simpa using hd
        rw [heq]
        exact gateFormalDegree_le_double xs M hM h g
    intro d hd
    have hh:=ih (xs++[gateFormalDegree xs g]) (2*M) (by omega) hnew d hd
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

lemma formalDegrees_entry_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (i : ℕ) :
    ((formalDegrees C)[i]?).getD 0≤2^C.gates.length := by
  apply natList_getD_bound
  simpa only [formalDegrees,mul_one] using formalDegree_fold_bound C.gates [] 1 le_rfl (by simp)

lemma outputFormalDegree_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (j : Fin C.outputs.length) :
    outputFormalDegree C j≤2^C.gates.length := formalDegrees_entry_le_exponential C C.outputs[j]

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma generator_integer_lift_degree {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) (F : MvPolynomial (Fin n) ℤ)
    (hF : MvPolynomial.map (Int.castRingHom ℚ) F=circuitPolynomials .rational C j) :
    F.totalDegree≤2^(C.gates.length+1) := by
  have hBound := (divisionFree_circuitPolynomials_totalDegree_le .rational C hValid hNoDiv j).trans
    (outputFormalDegree_le_exponential C j)
  change (circuitPolynomials .rational C j : MvPolynomial (Fin n) ℚ).totalDegree≤2^C.gates.length at hBound
  have hBound' : F.totalDegree≤2^C.gates.length := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro e he
    have hNe : (circuitPolynomials .rational C j : MvPolynomial (Fin n) ℚ).coeff e≠0 := by
      have hEq := congrArg (fun q : MvPolynomial (Fin n) ℚ => q.coeff e) hF
      have hMapNe : (MvPolynomial.map (Int.castRingHom ℚ) F).coeff e≠0 := by
        rw [MvPolynomial.coeff_map]
        exact (map_ne_zero_iff (Int.castRingHom ℚ) Int.cast_injective).mpr
          (MvPolynomial.mem_support_iff.mp he)
      intro hz
      exact hMapNe (hEq.trans hz)
    exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hNe)).trans hBound
  exact hBound'.trans (Nat.pow_le_pow_right (by omega) (by omega))
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma option_right_monomial {R σ:Type} [CommSemiring R] (m:Option σ →₀ ℕ) (r:R) :
    optionEquivRight R σ (monomial m r)=monomial m.some (Polynomial.monomial (m none) r) := by
  rw [optionEquivRight_apply,aeval_monomial,Finsupp.prod_option_index]
  · rw [MvPolynomial.monomial_eq,←Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,Option.elim_none,
      Option.elim_some,map_mul,mul_assoc]
    simp only [mul_comm,map_finsuppProd,map_pow]
    rfl
  · simp
  · intros;rw [pow_add]
lemma option_right_coefficient {R σ:Type} [CommSemiring R]
    (n:Option σ →₀ ℕ) (P:MvPolynomial (Option σ) R) :
    ((optionEquivRight R σ P).coeff n.some).coeff (n none)=P.coeff n := by
  induction P using MvPolynomial.induction_on' generalizing n with
  | monomial m r=>
    classical
    rw [option_right_monomial]
    simp only [MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,apply_ite,Polynomial.coeff_zero]
    by_cases hm:m=n
    · simp [hm]
    · rw [if_neg hm]
      by_cases hSome:m.some=n.some
      · rw [if_pos hSome,Polynomial.coeff_monomial]
        have hNone:m none≠n none := by
          intro hNone
          apply hm
          apply Finsupp.ext
          intro i
          cases i with
          | none=>exact hNone
          | some i=>exact congrArg (fun e:σ →₀ ℕ=>e i) hSome
        simp only [hNone,ite_false]
      · rw [if_neg hSome,Polynomial.coeff_zero]
  | add P Q hP hQ=>
    simp only [map_add,MvPolynomial.coeff_add,Polynomial.coeff_add,hP,hQ]
lemma option_right_coefficient_aux {R σ:Type} [CommSemiring R]
    (e:σ →₀ ℕ) (P:MvPolynomial (Option σ) R) (k:ℕ) :
    ((optionEquivRight R σ P).coeff e).coeff k=P.coeff (e.optionElim k) := by
  simpa using option_right_coefficient (e.optionElim k) P
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
noncomputable def finitePolynomialCoefficientEquiv (R:Type) [CommSemiring R] (n:ℕ) :
    MvPolynomial (Fin (n+1)) R ≃ₐ[R] MvPolynomial (Fin n) (Polynomial R) :=
  (MvPolynomial.renameEquiv R (_root_.finSuccEquiv n)).trans (MvPolynomial.optionEquivRight R (Fin n))
lemma finite_polynomial_coefficient_equiv_coeff {R:Type} [CommSemiring R] (n:ℕ)
    (P:MvPolynomial (Fin (n+1)) R) (e:Fin n →₀ ℕ) (k:ℕ) :
    ((finitePolynomialCoefficientEquiv R n P).coeff e).coeff k=P.coeff (e.cons k) := by
  change ((optionEquivRight R (Fin n) (rename (_root_.finSuccEquiv n) P)).coeff e).coeff k=_
  rw [option_right_coefficient_aux]
  have hMap:(e.cons k).mapDomain (_root_.finSuccEquiv n)=e.optionElim k := by
    apply Finsupp.ext
    intro i
    cases i <;> simp
  rw [←hMap,MvPolynomial.coeff_rename_mapDomain _ (_root_.finSuccEquiv n).injective]
lemma finite_polynomial_coefficient_degree_lt (n B:ℕ) (hB:0 < B)
    (P:MvPolynomial (Fin (n+1)) ℤ)
    (hSupport:∀m∈P.support,∀i,m i < B) (e:Fin n →₀ ℕ) :
    ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree < B := by
  by_cases hZero:(finitePolynomialCoefficientEquiv ℤ n P).coeff e=0
  · simpa only [hZero,Polynomial.natDegree_zero] using hB
  · have hCoeff:((finitePolynomialCoefficientEquiv ℤ n P).coeff e).coeff
        ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree≠0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hZero
    rw [finite_polynomial_coefficient_equiv_coeff] at hCoeff
    have hh:=hSupport _ (MvPolynomial.mem_support_iff.mpr hCoeff) 0
    simpa using hh
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma finite_polynomial_parameter_coefficient_degree {R : Type} [CommRing R] {n : ℕ}
    (H : MvPolynomial (Fin (n+1)) R) (e : Fin n →₀ ℕ) :
    ((finitePolynomialCoefficientEquiv R n H).coeff e).natDegree≤H.totalDegree := by
  classical
  by_cases hz : (finitePolynomialCoefficientEquiv R n H).coeff e=0
  · simp [hz]
  · have hNe := Polynomial.leadingCoeff_ne_zero.mpr hz
    rw [Polynomial.leadingCoeff,finite_polynomial_coefficient_equiv_coeff] at hNe
    have hMem := MvPolynomial.mem_support_iff.mpr hNe
    have h := MvPolynomial.degreeOf_le_iff.mp (MvPolynomial.degreeOf_le_totalDegree H 0) _ hMem
    simpa only [Finsupp.cons_zero] using h
lemma finite_polynomial_parameter_source_degree {R : Type} [CommRing R] {n : ℕ}
    (H : MvPolynomial (Fin (n+1)) R) :
    (finitePolynomialCoefficientEquiv R n H).totalDegree≤H.totalDegree := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro e he
  have hNe : (finitePolynomialCoefficientEquiv R n H).coeff e≠0 := MvPolynomial.mem_support_iff.mp he
  obtain ⟨g,hg⟩ : ∃ g,((finitePolynomialCoefficientEquiv R n H).coeff e).coeff g≠0 := by
    by_contra h
    apply hNe
    ext g
    simpa using not_exists.mp h g
  rw [finite_polynomial_coefficient_equiv_coeff] at hg
  have h := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hg)
  have hSum : (e.cons g).sum (fun _ k => k)=g+e.sum (fun _ k => k) := by
    simp [Finsupp.sum_fintype,Fin.sum_univ_succ]
  rw [hSum] at h
  exact (Nat.le_add_left (e.sum (fun _ k => k)) g).trans h
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma parametric_circuit_integer_lift_degrees {r : ℕ} (C : ArithmeticCircuit (r+1))
    (hOutput : C.outputs.length=r+1) (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (H : Fin (r+1) → MvPolynomial (Fin (r+1)) ℤ)
    (hHQ : ∀ j,MvPolynomial.map (Int.castRingHom ℚ) (H j)=
      circuitPolynomials .rational C (Fin.cast hOutput.symm j)) :
    ∀ j,(H j).totalDegree≤2^(C.gates.length+1) := by
  intro j
  apply generator_integer_lift_degree C hValid ?_ (Fin.cast hOutput.symm j) (H j) (hHQ j)
  intro g hg
  cases g <;> try trivial
  exact hNoDiv _ hg
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
lemma shiftPolynomial_pderiv {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) (i : σ) :
    MvPolynomial.pderiv i (shiftPolynomial r p)=shiftPolynomial r (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>
    simp only [shiftPolynomial] at *
    change MvPolynomial.pderiv i ((MvPolynomial.bind₁ (fun j=>MvPolynomial.X j+MvPolynomial.C (r j))) p)=
      (MvPolynomial.bind₁ (fun j=>MvPolynomial.X j+MvPolynomial.C (r j))) (MvPolynomial.pderiv i p) at hp
    obtain rfl|h:=eq_or_ne j i
    · simp [hp,Derivation.leibniz,smul_eq_mul]
    · simp [hp,Derivation.leibniz,smul_eq_mul,MvPolynomial.pderiv_X_of_ne h]
lemma eval_zero_shiftPolynomial {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) :
    MvPolynomial.eval (fun _=>0) (shiftPolynomial r p)=MvPolynomial.eval r p := by
  induction p using MvPolynomial.induction_on with
  | C a=>simp [shiftPolynomial]
  | add p q hp hq=>simpa only [shiftPolynomial,map_add] using congrArg₂ (·+·) hp hq
  | mul_X p j hp=>simpa [shiftPolynomial,map_mul] using congrArg (fun a=>a*r j) hp
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
namespace APSCounting893.Main
lemma coefficient_zero_eq_eval_zero {K σ : Type} [CommRing K] (p : MvPolynomial σ K) :
    p.coeff 0=MvPolynomial.eval (fun _=>0) p := by
  simpa only [MvPolynomial.eval_zero'] using (show p.coeff 0=MvPolynomial.constantCoeff p from rfl)
lemma coefficient_single_eq_eval_zero_pderiv {K σ : Type} [CommRing K]
    (p : MvPolynomial σ K) (i : σ) :
    p.coeff (Finsupp.single i 1)=MvPolynomial.eval (fun _=>0) (MvPolynomial.pderiv i p) := by
  classical
  rw [←coefficient_zero_eq_eval_zero,MvPolynomial.coeff_pderiv]
  simp
lemma shiftPolynomial_constant_coefficient {K σ : Type} [CommRing K] (r : σ → K) (p : MvPolynomial σ K) :
    (shiftPolynomial r p).coeff 0=MvPolynomial.eval r p := by
  rw [coefficient_zero_eq_eval_zero,eval_zero_shiftPolynomial]
lemma shiftPolynomial_linear_coefficient {K σ : Type} [CommRing K]
    (r : σ → K) (p : MvPolynomial σ K) (i : σ) :
    (shiftPolynomial r p).coeff (Finsupp.single i 1)=MvPolynomial.eval r (MvPolynomial.pderiv i p) := by
  rw [coefficient_single_eq_eval_zero_pderiv,shiftPolynomial_pderiv,eval_zero_shiftPolynomial]
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p
lemma polynomialAtParameter_pderiv_succ {K : Type} [CommRing K] {n : ℕ} (p : Polynomial K) (i : Fin n) :
    MvPolynomial.pderiv i.succ (polynomialAtParameter n p)=0 := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [map_add,hp,hq,add_zero]
  | monomial k a=>
    simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial]
    simp [Derivation.leibniz,smul_eq_mul,MvPolynomial.pderiv_X_of_ne (Ne.symm (Fin.succ_ne_zero i))]
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_monomial {K : Type} [CommRing K] {n : ℕ}
    (u : Fin n →₀ ℕ) (r : ℕ) (a : K) :
    flattenPolynomialParameter (MvPolynomial.monomial u (Polynomial.monomial r a)) =
      MvPolynomial.monomial (u.cons r) a := by
  classical
  rw [flattenPolynomialParameter,MvPolynomial.eval₂Hom_monomial]
  simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
    MvPolynomial.monomial_eq,Finsupp.prod_pow]
  rw [Fin.prod_univ_succ]
  simp only [Finsupp.cons_zero,Finsupp.cons_succ]
  ring
lemma flatten_polynomial_parameter_coeff {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) (u : Fin n →₀ ℕ) (r : ℕ) :
    (flattenPolynomialParameter p).coeff (u.cons r) = (p.coeff u).coeff r := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,Polynomial.coeff_add] at hp hq ⊢
    rw [hp,hq]
  | monomial v a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,
        Polynomial.coeff_add] at ha hb ⊢
      rw [ha,hb]
    | monomial j a =>
      rw [flatten_polynomial_parameter_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
      by_cases huv : v = u
      · subst v
        by_cases hj : j = r
        · subst j
          simp
        · have hne : u.cons j ≠ u.cons r := by
            intro h
            exact hj (congrArg (fun e : Fin (n+1) →₀ ℕ => e 0) h)
          simp [hne,hj,Ne.symm hj,Polynomial.coeff_monomial]
      · have hne : v.cons j ≠ u.cons r := by
          intro h
          apply huv
          ext i
          exact congrArg (fun e : Fin (n+1) →₀ ℕ => e i.succ) h
        simp [hne,huv,Ne.symm huv]
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_polynomial_coefficient_equiv_flatten {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) :
    finitePolynomialCoefficientEquiv R n (flattenPolynomialParameter p) = p := by
  ext u r
  rw [finite_polynomial_coefficient_equiv_coeff,flatten_polynomial_parameter_coeff]
lemma generator_auxiliary_flatten_eq_equiv_symm {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) :
    flattenPolynomialParameter p = (finitePolynomialCoefficientEquiv R n).symm p := by
  apply (finitePolynomialCoefficientEquiv R n).injective
  rw [finite_polynomial_coefficient_equiv_flatten,AlgEquiv.apply_symm_apply]
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 500000
open MvPolynomial
namespace APSCounting893.Main

lemma homogenizeAll_coefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (d : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.map f (homogenizeAll d p)=homogenizeAll d (MvPolynomial.map f p) := by
  classical
  unfold homogenizeAll
  rw [map_sum]
  simp only [MvPolynomial.map_monomial,MvPolynomial.coeff_map]
  apply (Finset.sum_subset (MvPolynomial.support_map_subset f p) ?_).symm
  intro e he hne
  have hz : f (p.coeff e)=0 := by
    by_contra hn
    exact hne (by simpa only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] using hn)
  rw [hz]
  exact MvPolynomial.monomial_zero

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial
namespace APSCounting893.Main


lemma equationWithAux_eq_auxiliaryEquation (F : RawMap) (c alpha : Fin F.n → ℂ)
    (i : Fin (F.n+(F.n+1))) : equationWithAux F c alpha i=auxiliaryEquation F.F c alpha i := by
  unfold equationWithAux affineLineEquations auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun f => MvPolynomial.map f (F.F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]

lemma auxiliaryEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryEquation F c alpha i)=
      auxiliaryEquation (fun j => MvPolynomial.map f (F j)) (fun j => f (c j)) (fun j => f (alpha j)) i := by
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun g => MvPolynomial.map g (F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]


lemma auxiliaryHForm_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (lambda : Fin (n+1) → K) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryHForm lambda)=auxiliaryHForm (fun j => f (lambda j)) := by
  simp [auxiliaryHForm,map_sum]

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 800000
open MvPolynomial
namespace APSCounting893.Main



lemma perturbedEquation_eq_auxiliary (F : RawMap) (c alpha : Fin F.n → ℂ)
    (degrees : Fin (F.n+(F.n+1)) → ℕ) (i : Fin (F.n+(F.n+1))) :
    perturbedEquation F c alpha degrees i=auxiliaryPerturbedEquation F.F c alpha degrees i := by
  simp only [perturbedEquation,homogenizedEquation,auxiliaryPerturbedEquation,
    equationWithAux_eq_auxiliaryEquation]

lemma resultantFor_eq_auxiliary (F : RawMap) (c alpha : Fin F.n → ℂ)
    (lambda : Fin (F.n+1) → ℂ) (degrees : Fin (F.n+(F.n+1)) → ℕ) :
    resultantFor F c alpha lambda degrees=auxiliaryResultant F.F c alpha lambda degrees := by
  unfold resultantFor auxiliaryResultant
  apply congrArg (homogeneousResultant _)
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    rfl
  · simp only [Fin.lastCases_castSucc,perturbedEquation_eq_auxiliary]

lemma auxiliaryPerturbedEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (degrees : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryPerturbedEquation F c alpha degrees i)=
      auxiliaryPerturbedEquation (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) degrees i := by
  simp only [auxiliaryPerturbedEquation,map_add,homogenizeAll_coefficient_map,auxiliaryEquation_map,
    map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X]

lemma homogeneousResultant_coefficient_map {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) K) :
    f (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map f (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : f.comp (Int.castRingHom K)=Int.castRingHom L := by ext z;simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl

lemma auxiliaryResultant_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lambda : Fin (n+1) → K) (degrees : Fin (n+(n+1)) → ℕ) :
    MvPolynomial.map f (auxiliaryResultant F c alpha lambda degrees)=
      auxiliaryResultant (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) (fun j => f (lambda j)) degrees := by
  unfold auxiliaryResultant
  rw [homogeneousResultant_coefficient_map]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,auxiliaryHForm_map]
  · simp only [Fin.lastCases_castSucc,auxiliaryPerturbedEquation_map]

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).sum
lemma native_bounded_sum_range :
    ComputableTidilyInPolyTime List.range encUnary (encList encNat) := by
  have h:=(map unary_to_binary).comp range
  apply h.of_enc_eq
  intro n
  congr 1
  exact (List.map_id (List.range n)).symm
lemma native_boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinarySum n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact binary_sum.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma boundedBinarySum_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinarySum n term x=∑ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinarySum
  rw [min_eq_left hn]
  have h (m : ℕ) : ((List.range m).map (fun i=>term (x,i))).sum=
      ∑ i∈Finset.range m,term (x,i) := by
    induction m with
    | zero=>simp
    | succ m hm=>
      simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
        List.sum_nil,add_zero,Finset.sum_range_succ,hm]
  rw [h]
  exact (Fin.sum_univ_eq_sum_range (fun i=>term (x,i)) (n x)).symm
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedAll (n : Word → ℕ) (test : Word × ℕ → Bool) (x : Word) : Bool:=
  decide (boundedBinarySum n (fun q=>if test q then 0 else 1) x=0)
lemma native_boundedAll (n : Word → ℕ) (test : Word × ℕ → Bool)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime test (encPair encBits encNat) encBool) :
    ComputableTidilyInPolyTime (boundedAll n test) encBits encBool:=
  decide_eq' (native_boundedBinarySum n (fun q=>if test q then 0 else 1)
    hn (ht.cond (const 0) (const 1))) (const 0)
lemma boundedAll_correct (n : Word → ℕ) (test : Word × ℕ → Bool) (x : Word)
    (hn : n x ≤ x.length) : boundedAll n test x=true ↔ ∀ i : Fin (n x),test (x,i.val)=true := by
  unfold boundedAll
  rw [decide_eq_true_eq,boundedBinarySum_of_le _ _ x hn,Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ,true_implies]
  constructor
  · intro h i
    have hh:=h i
    cases hi : test (x,i.val) <;> simp only [hi,Bool.false_eq_true,ite_false,ite_true] at hh ⊢
    omega
  · intro h i
    simp only [h i,ite_true]
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedKroneckerPower (q : Word × (ℕ × ℕ)) : ℕ := q.2.1^(min q.2.2 q.1.length)
lemma native_boundedKroneckerPower :
    ComputableTidilyInPolyTime boundedKroneckerPower (encPair encBits (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  have hlen := length_bits.comp hi.fst'
  have hindex := hi.snd'.snd'
  have hlength := unary_to_binary.comp hlen
  have hclamp := ite_decide (binary_le' hindex hlength) hindex hlength
  have hclamp' : ComputableTidilyInPolyTime (fun q : Word × (ℕ × ℕ)=>min q.2.2 q.1.length)
      (encPair encBits (encPair encNat encNat)) encNat := by
    apply hclamp.of_enc_eq
    intro q
    by_cases hq : q.2.2≤q.1.length
    · simp only [Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [Function.comp_apply,hq,ite_false,min_eq_right (by omega : q.1.length≤q.2.2)]
  have he := binary_to_unary_bounded hclamp' hlen (fun q=>Nat.min_le_right _ _)
  exact (binary_pow' hi.snd'.fst' he).of_enc_eq (fun _=>rfl)
lemma boundedKroneckerPower_of_le (x : Word) (B i : ℕ) (hi : i≤x.length) :
    boundedKroneckerPower (x,(B,i))=B^i := by simp only [boundedKroneckerPower,min_eq_left hi]
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def shiftedBoxDigit (B A offset : Word → ℕ) (q : Word × ℕ) : ℕ:=
  A q.1/boundedKroneckerPower (q.1,(B q.1,offset q.1+q.2))%B q.1
lemma native_shiftedBoxDigit (B A offset : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ho : ComputableTidilyInPolyTime offset encBits encNat) :
    ComputableTidilyInPolyTime (shiftedBoxDigit B A offset) (encPair encBits encNat) encNat := by
  have hx:=fst encBits encNat
  have hi:=binary_add' (ho.comp hx) (snd encBits encNat)
  exact binary_mod' (binary_div' (hA.comp hx)
    (native_boundedKroneckerPower.comp (hx.prod ((hB.comp hx).prod hi)))) (hB.comp hx)
lemma shiftedBoxDigit_correct (B A offset : Word → ℕ) (x : Word) (i : ℕ)
    (hi : offset x+i ≤ x.length) :
    shiftedBoxDigit B A offset (x,i)=A x/(B x)^(offset x+i)%B x := by
  simp only [shiftedBoxDigit,boundedKroneckerPower_of_le x (B x) (offset x+i) hi]

def boxCoordinateMatch (n B A offset : Word → ℕ) (expected : Word × ℕ → ℕ) : Word → Bool:=
  boundedAll n (fun q=>decide (shiftedBoxDigit B A offset q=expected q))
lemma native_boxCoordinateMatch (n B A offset : Word → ℕ) (expected : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ho : ComputableTidilyInPolyTime offset encBits encNat)
    (he : ComputableTidilyInPolyTime expected (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boxCoordinateMatch n B A offset expected) encBits encBool:=
  native_boundedAll n _ hn (decide_eq' (native_shiftedBoxDigit B A offset hB hA ho) he)
lemma boxCoordinateMatch_correct (n B A offset : Word → ℕ) (expected : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) (ho : offset x+n x ≤ x.length) :
    boxCoordinateMatch n B A offset expected x=true ↔
      ∀ i : Fin (n x),A x/(B x)^(offset x+i.val)%B x=expected (x,i.val) := by
  rw [boxCoordinateMatch,boundedAll_correct n _ x hn]
  apply forall_congr'
  intro i
  rw [decide_eq_true_eq,shiftedBoxDigit_correct B A offset x i.val (by have hh:=i.isLt;omega)]

def boxCoordinateSum (n B A offset : Word → ℕ) : Word → ℕ:=
  boundedBinarySum n (shiftedBoxDigit B A offset)
lemma native_boxCoordinateSum (n B A offset : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ho : ComputableTidilyInPolyTime offset encBits encNat) :
    ComputableTidilyInPolyTime (boxCoordinateSum n B A offset) encBits encNat:=
  native_boundedBinarySum n _ hn (native_shiftedBoxDigit B A offset hB hA ho)
lemma boxCoordinateSum_correct (n B A offset : Word → ℕ) (x : Word)
    (hn : n x ≤ x.length) (ho : offset x+n x ≤ x.length) :
    boxCoordinateSum n B A offset x=∑ i : Fin (n x),A x/(B x)^(offset x+i.val)%B x := by
  rw [boxCoordinateSum,boundedBinarySum_of_le _ _ x hn]
  apply Finset.sum_congr rfl
  intro i hi
  exact shiftedBoxDigit_correct B A offset x i.val (by have hh:=i.isLt;omega)
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
noncomputable def boxCoordinateVector (n B A offset : Word → ℕ) (x : Word) : Fin (n x) →₀ ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>A x/(B x)^(offset x+i.val)%B x)
def singleCoordinateExpected (I E : Word → ℕ) (q : Word × ℕ) : ℕ:=
  if q.2=I q.1 then E q.1 else 0
lemma native_singleCoordinateExpected (I E : Word → ℕ)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ComputableTidilyInPolyTime (singleCoordinateExpected I E) (encPair encBits encNat) encNat :=
  ite_decide (decide_eq' (snd encBits encNat) (hI.comp (fst encBits encNat)))
    (hE.comp (fst encBits encNat)) (const 0)
def boxSingleFlag (n B A offset I E : Word → ℕ) : Word → Bool:=
  boxCoordinateMatch n B A offset (singleCoordinateExpected I E)
lemma native_boxSingleFlag (n B A offset I E : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ho : ComputableTidilyInPolyTime offset encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ComputableTidilyInPolyTime (boxSingleFlag n B A offset I E) encBits encBool:=
  native_boxCoordinateMatch n B A offset _ hn hB hA ho (native_singleCoordinateExpected I E hI hE)
lemma boxSingleFlag_correct (n B A offset I E : Word → ℕ) (x : Word)
    (hn : n x ≤ x.length) (ho : offset x+n x ≤ x.length)
    (i : Fin (n x)) (hI : I x=i.val) :
    boxSingleFlag n B A offset I E x=true ↔
      Finsupp.single i (E x)=boxCoordinateVector n B A offset x := by
  classical
  rw [boxSingleFlag,boxCoordinateMatch_correct n B A offset _ x hn ho]
  constructor
  · intro h
    apply Finsupp.ext
    intro j
    have hh:=h j
    simpa only [singleCoordinateExpected,hI,boxCoordinateVector,Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.single_apply,Fin.ext_iff,eq_comm] using hh.symm
  · intro h j
    have hh:=congrArg (fun e : Fin (n x) →₀ ℕ=>e j) h
    simpa only [singleCoordinateExpected,hI,boxCoordinateVector,Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.single_apply,Fin.ext_iff,eq_comm] using hh.symm

def boxDoubleFlag (n B A offset I E J F : Word → ℕ) : Word → Bool:=
  boxCoordinateMatch n B A offset
    (fun q=>singleCoordinateExpected I E q+singleCoordinateExpected J F q)
lemma native_boxDoubleFlag (n B A offset I E J F : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hA : ComputableTidilyInPolyTime A encBits encNat)
    (ho : ComputableTidilyInPolyTime offset encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat)
    (hJ : ComputableTidilyInPolyTime J encBits encNat)
    (hF : ComputableTidilyInPolyTime F encBits encNat) :
    ComputableTidilyInPolyTime (boxDoubleFlag n B A offset I E J F) encBits encBool:=
  native_boxCoordinateMatch n B A offset _ hn hB hA ho
    (binary_add' (native_singleCoordinateExpected I E hI hE) (native_singleCoordinateExpected J F hJ hF))
lemma boxDoubleFlag_correct (n B A offset I E J F : Word → ℕ) (x : Word)
    (hn : n x ≤ x.length) (ho : offset x+n x ≤ x.length)
    (i j : Fin (n x)) (hI : I x=i.val) (hJ : J x=j.val) :
    boxDoubleFlag n B A offset I E J F x=true ↔
      Finsupp.single i (E x)+Finsupp.single j (F x)=boxCoordinateVector n B A offset x := by
  classical
  rw [boxDoubleFlag,boxCoordinateMatch_correct n B A offset _ x hn ho]
  constructor
  · intro h
    apply Finsupp.ext
    intro k
    have hh:=h k
    simpa only [singleCoordinateExpected,hI,hJ,boxCoordinateVector,Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.add_apply,Finsupp.single_apply,Fin.ext_iff,eq_comm] using hh.symm
  · intro h k
    have hh:=congrArg (fun e : Fin (n x) →₀ ℕ=>e k) h
    simpa only [singleCoordinateExpected,hI,hJ,boxCoordinateVector,Finsupp.coe_equivFunOnFinite_symm,
      Finsupp.add_apply,Finsupp.single_apply,Fin.ext_iff,eq_comm] using hh.symm
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
structure ResultantCoefficientData where
  n : Word → ℕ
  row : Word → ℕ
  degree : Word → ℕ
  innerBase : Word → ℕ
  exponent : Word → ℕ
  outerBase : Word → ℕ
  gridPoint : Word → ℕ
  coefficient : Word → Word
  scalar : Word × ℕ → Bool × ℕ
structure ResultantCoefficientDataNative (P : ResultantCoefficientData) : Prop where
  n_native : ComputableTidilyInPolyTime P.n encBits encNat
  row_native : ComputableTidilyInPolyTime P.row encBits encNat
  degree_native : ComputableTidilyInPolyTime P.degree encBits encNat
  innerBase_native : ComputableTidilyInPolyTime P.innerBase encBits encNat
  exponent_native : ComputableTidilyInPolyTime P.exponent encBits encNat
  outerBase_native : ComputableTidilyInPolyTime P.outerBase encBits encNat
  gridPoint_native : ComputableTidilyInPolyTime P.gridPoint encBits encNat
  coefficient_native : ComputableTidilyInPolyTime P.coefficient encBits encBits
  scalar_native : ComputableTidilyInPolyTime P.scalar (encPair encBits encNat) (encPair encBool encNat)
def pullCoefficientData (P : ResultantCoefficientData) (f : Word → Word) : ResultantCoefficientData where
  n:=P.n ∘ f
  row:=P.row ∘ f
  degree:=P.degree ∘ f
  innerBase:=P.innerBase ∘ f
  exponent:=P.exponent ∘ f
  outerBase:=P.outerBase ∘ f
  gridPoint:=P.gridPoint ∘ f
  coefficient:=P.coefficient ∘ f
  scalar:=fun q=>P.scalar (f q.1,q.2)
lemma pull_coefficient_data_native (P : ResultantCoefficientData) (f : Word → Word)
    (hP : ResultantCoefficientDataNative P) (hf : ComputableTidilyInPolyTime f encBits encBits) :
    ResultantCoefficientDataNative (pullCoefficientData P f) := by
  exact ⟨hP.n_native.comp hf,hP.row_native.comp hf,hP.degree_native.comp hf,
    hP.innerBase_native.comp hf,hP.exponent_native.comp hf,hP.outerBase_native.comp hf,
    hP.gridPoint_native.comp hf,hP.coefficient_native.comp hf,
    hP.scalar_native.comp ((hf.comp (fst encBits encNat)).prod (snd encBits encNat))⟩
def coefficientAffineCount (P : ResultantCoefficientData) (x : Word) : ℕ:=P.n x+(P.n x+1)
def coefficientHomogeneousCount (P : ResultantCoefficientData) (x : Word) : ℕ:=coefficientAffineCount P x+1
def coefficientLineIndex (P : ResultantCoefficientData) (x : Word) : ℕ:=P.row x-(P.n x+1)
lemma coefficient_affine_count_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientAffineCount P) encBits encNat:=
  binary_add' hP.n_native (binary_add' hP.n_native (const 1))
lemma coefficient_homogeneous_count_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientHomogeneousCount P) encBits encNat:=
  binary_add' (coefficient_affine_count_native P hP) (const 1)
lemma coefficient_line_index_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLineIndex P) encBits encNat:=
  binary_sub' hP.row_native (binary_add' hP.n_native (const 1))
def coefficientGraphFlag (P : ResultantCoefficientData) (x : Word) : Bool:=decide (P.row x < P.n x+1)
def coefficientLastFlag (P : ResultantCoefficientData) (x : Word) : Bool:=decide (P.row x=coefficientAffineCount P x)
lemma coefficient_graph_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientGraphFlag P) encBits encBool:=
  binary_lt' hP.row_native (binary_add' hP.n_native (const 1))
lemma coefficient_last_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLastFlag P) encBits encBool:=
  decide_eq' hP.row_native (coefficient_affine_count_native P hP)
def coefficientGraphVariableFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxSingleFlag (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1)
    (fun x=>P.n x+P.row x) (fun _=>1)
def coefficientGraphCoefficientFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxCoordinateMatch (fun x=>P.n x+1) P.innerBase P.exponent (fun x=>P.n x+1) (fun _=>0)
def coefficientLineVariableFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxSingleFlag (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1)
    (fun x=>P.n x+coefficientLineIndex P x) (fun _=>1)
def coefficientLineProjectionFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxSingleFlag (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1)
    (fun x=>P.n x+P.n x) (fun _=>1)
def coefficientLineDirectionFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxCoordinateMatch (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1) (fun _=>0)
def coefficientHomogenizingFlag (P : ResultantCoefficientData) (x : Word) : Bool:=
  decide (shiftedBoxDigit P.innerBase P.exponent (fun _=>0) (x,0)=
    P.degree x-boxCoordinateSum (coefficientAffineCount P) P.innerBase P.exponent (fun _=>1) x)
def coefficientPerturbationFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxSingleFlag (coefficientHomogeneousCount P) P.innerBase P.exponent (fun _=>0)
    (fun x=>P.row x+1) P.degree

def coefficientLeadingFlag (P : ResultantCoefficientData) : Word → Bool:=
  boxSingleFlag (coefficientHomogeneousCount P) P.innerBase P.exponent (fun _=>0) (fun _=>0) (fun _=>2)
def coefficientLinearFlag (P : ResultantCoefficientData) (J : Word → ℕ) : Word → Bool:=
  boxDoubleFlag (coefficientHomogeneousCount P) P.innerBase P.exponent (fun _=>0)
    (fun _=>0) (fun _=>1) (fun x=>P.n x+J x+1) (fun _=>1)
def coefficientQuadraticFlag (P : ResultantCoefficientData) (J : Word → ℕ) : Word → Bool:=
  boxSingleFlag (coefficientHomogeneousCount P) P.innerBase P.exponent (fun _=>0)
    (fun x=>J x+1) (fun _=>2)
lemma coefficient_graph_variable_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientGraphVariableFlag P) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_affine_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 1) (binary_add' hP.n_native hP.row_native) (const 1)
lemma coefficient_graph_coefficient_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientGraphCoefficientFlag P) encBits encBool:=
  native_boxCoordinateMatch _ _ _ _ _ (binary_add' hP.n_native (const 1)) hP.innerBase_native
    hP.exponent_native (binary_add' hP.n_native (const 1)) (const 0)
lemma coefficient_line_variable_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLineVariableFlag P) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_affine_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 1) (binary_add' hP.n_native (coefficient_line_index_native P hP)) (const 1)
lemma coefficient_line_projection_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLineProjectionFlag P) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_affine_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 1) (binary_add' hP.n_native hP.n_native) (const 1)
lemma coefficient_line_direction_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLineDirectionFlag P) encBits encBool:=
  native_boxCoordinateMatch _ _ _ _ _ (coefficient_affine_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 1) (const 0)
lemma coefficient_homogenizing_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientHomogenizingFlag P) encBits encBool := by
  have hHead:=(native_shiftedBoxDigit P.innerBase P.exponent (fun _=>0)
    hP.innerBase_native hP.exponent_native (const 0)).comp ((id' (encIn:=encBits)).prod (const 0))
  have hSum:=native_boxCoordinateSum _ _ _ _ (coefficient_affine_count_native P hP)
    hP.innerBase_native hP.exponent_native (const 1)
  exact decide_eq' hHead (binary_sub' hP.degree_native hSum)
lemma coefficient_perturbation_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientPerturbationFlag P) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_homogeneous_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 0) (binary_add' hP.row_native (const 1)) hP.degree_native
lemma coefficient_leading_flag_native (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (coefficientLeadingFlag P) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_homogeneous_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 0) (const 0) (const 2)
lemma coefficient_linear_flag_native (P : ResultantCoefficientData) (J : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hJ : ComputableTidilyInPolyTime J encBits encNat) :
    ComputableTidilyInPolyTime (coefficientLinearFlag P J) encBits encBool:=
  native_boxDoubleFlag _ _ _ _ _ _ _ _ (coefficient_homogeneous_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 0) (const 0) (const 1)
      (binary_add' (binary_add' hP.n_native hJ) (const 1)) (const 1)
lemma coefficient_quadratic_flag_native (P : ResultantCoefficientData) (J : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hJ : ComputableTidilyInPolyTime J encBits encNat) :
    ComputableTidilyInPolyTime (coefficientQuadraticFlag P J) encBits encBool:=
  native_boxSingleFlag _ _ _ _ _ _ (coefficient_homogeneous_count_native P hP) hP.innerBase_native
    hP.exponent_native (const 0) (binary_add' hJ (const 1)) (const 2)
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
/-- The outer monomial index has generator first and the four auxiliary exponents next. -/
def generatorCoefficientIndex (P : ResultantCoefficientData) (x : Word) : ℕ :=
  P.gridPoint x % P.outerBase x
def generatorCoefficientZeroFlag (P : ResultantCoefficientData) (x : Word) : Bool :=
  decide (generatorCoefficientIndex P x = 0)
def generatorAuxiliaryZeroFlag (P : ResultantCoefficientData) : Word → Bool :=
  boxCoordinateMatch (fun _ => 4) P.outerBase P.gridPoint (fun _ => 1) (fun _ => 0)
def generatorAuxiliarySingleFlag (P : ResultantCoefficientData) (J E : Word → ℕ) : Word → Bool :=
  boxSingleFlag (fun _ => 4) P.outerBase P.gridPoint (fun _ => 1) J E
def generatorCoefficientScalarData (P : ResultantCoefficientData) (b : Word → ℕ) : ResultantCoefficientData :=
  { P with scalar := fun q =>
    if generatorCoefficientIndex P q.1 < b q.1
      then P.scalar (q.1,q.2*b q.1+generatorCoefficientIndex P q.1) else (false,0) }
lemma generator_coefficient_index_native (P : ResultantCoefficientData)
    (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (generatorCoefficientIndex P) encBits encNat :=
  binary_mod' hP.gridPoint_native hP.outerBase_native
lemma generator_coefficient_zero_flag_native (P : ResultantCoefficientData)
    (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (generatorCoefficientZeroFlag P) encBits encBool :=
  decide_eq' (generator_coefficient_index_native P hP) (const 0)
lemma generator_auxiliary_zero_flag_native (P : ResultantCoefficientData)
    (hP : ResultantCoefficientDataNative P) :
    ComputableTidilyInPolyTime (generatorAuxiliaryZeroFlag P) encBits encBool :=
  native_boxCoordinateMatch _ _ _ _ _ (const 4) hP.outerBase_native hP.gridPoint_native (const 1) (const 0)
lemma generator_auxiliary_single_flag_native (P : ResultantCoefficientData) (J E : Word → ℕ)
    (hP : ResultantCoefficientDataNative P)
    (hJ : ComputableTidilyInPolyTime J encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ComputableTidilyInPolyTime (generatorAuxiliarySingleFlag P J E) encBits encBool :=
  native_boxSingleFlag _ _ _ _ _ _ (const 4) hP.outerBase_native hP.gridPoint_native (const 1) hJ hE
lemma generator_coefficient_scalar_data_native (P : ResultantCoefficientData) (b : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hb : ComputableTidilyInPolyTime b encBits encNat) :
    ResultantCoefficientDataNative (generatorCoefficientScalarData P b) := by
  have hx := fst encBits encNat
  have hi := snd encBits encNat
  refine ⟨hP.n_native,hP.row_native,hP.degree_native,hP.innerBase_native,hP.exponent_native,
    hP.outerBase_native,hP.gridPoint_native,hP.coefficient_native,?_⟩
  exact ite_decide
    (binary_lt' ((generator_coefficient_index_native P hP).comp hx) (hb.comp hx))
    (hP.scalar_native.comp (hx.prod
      (binary_add' (binary_mul' hi (hb.comp hx)) ((generator_coefficient_index_native P hP).comp hx))))
    (const (false,0))
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_modAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_add' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_mul' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  have hp := hi.fst'
  exact binary_mod' (binary_sub' (binary_add' (binary_mod' hi.snd'.fst' hp) hp)
    (binary_mod' hi.snd'.snd' hp)) hp

lemma native_modSigned : ComputableTidilyInPolyTime
    (fun q : ℕ × (Bool × ℕ) => modSigned q.1 q.2)
    (encPair encNat (encPair encBool encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  have hnegative := native_modSub.comp (hi.fst'.prod ((const 0).prod hi.snd'.snd'))
  have hpositive := binary_mod' hi.snd'.snd' hi.fst'
  exact hi.snd'.fst'.cond hnegative hpositive

lemma native_residueJetAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  have hprod := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))
  have hleft := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.snd'))
  have hright := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.fst'))
  exact hprod.prod (native_modAdd.comp (hi.fst'.prod (hleft.prod hright)))

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_residueFractionAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionAdd residueJetAdd residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionSub residueJetSub residueJetMul modAdd modMul modSub encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionMul residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionDiv : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionDiv q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionDiv residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_getElem_binary {α γ : Type} (encA : α ↪ Word) (encI : γ ↪ Word)
    (list : γ → List α) (index : γ → ℕ) (fallback : α)
    (hl : ComputableTidilyInPolyTime list encI (encList encA))
    (hi : ComputableTidilyInPolyTime index encI encNat) :
    ComputableTidilyInPolyTime (fun x => (list x)[index x]?) encI (encOption encA) := by
  have hlen := unary_to_binary.comp ((length_list encA).comp hl)
  have hguard := binary_lt' hi hlen
  have hget := (optionSome encA).comp (listGetD_binary fallback hl hi)
  have hh := hguard.ite_decide hget (const (none : Option α))
  apply hh.of_enc_eq
  intro x
  by_cases h : index x < (list x).length
  · simp [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  · simp [h,List.getElem?_eq_none (by omega : (list x).length ≤ index x)]

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev FormulaDescriptor := ℕ × (ℕ × Word)
def encFormulaDescriptor : FormulaDescriptor ↪ Word := encPair encNat (encPair encNat encBits)
def fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor) (path : List ℕ) : FormulaDescriptor :=
  if path.isEmpty then root else
    ((List.ofFn (fun i=>children i path.tail))[path.headD 0]?).getD (0,(0,[]))
lemma native_fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor)
    (hChildren : ∀ i,ComputableTidilyInPolyTime (children i) (encList encNat) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (fixedDescriptorDispatch m root children)
      (encList encNat) encFormulaDescriptor := by
  have hcs:=mapConst (List.finRange m) (fun i _=>(hChildren i).comp (tail (encA:=encNat)))
  have hget:=native_getElem_binary encFormulaDescriptor _ _ _ (0,(0,[])) hcs (headD (encA:=encNat) 0)
  have hval:=optionGetDWithInput hget (const (0,(0,[])))
  have hh:=(listIsEmpty (encA:=encNat)).cond (const root) hval
  exact hh.of_enc_eq (fun path=>by simp only [fixedDescriptorDispatch,List.ofFn_eq_map];rfl)
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (q : Word × List ℕ) : ℕ × (ℕ × Word) :=
  if q.2.isEmpty then (tag,(N q.1,[]))
  else if q.2.headD 0 < N q.1 then describe (source (q.1,q.2.headD 0),q.2.tail)
    else (0,(0,[]))
lemma native_aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (aggregationFormulaDescriptor N tag source describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hn:=hN.comp hx
  have hi:=(headD (encA:=encNat) (encL:=encList encNat) 0).comp hp
  have ht:=(tail (encA:=encNat) (encL:=encList encNat)).comp hp
  have hz:=((listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp)
  have hRoot:=(const (encMid:=encNat) tag).prod (hn.prod (const (encMid:=encBits) ([] : Word)))
  have hChild:=hDescribe.comp ((hSource.comp (hx.prod hi)).prod ht)
  exact (hz.cond hRoot ((ite_decide (binary_lt' hi hn) hChild
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))))).of_enc_eq (fun _=>rfl)
lemma uniform_rational_formula_sum (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.sum (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 5 source describe,
    (native_aggregationFormulaDescriptor N 5 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
lemma uniform_rational_formula_prod (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.prod (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 6 source describe,
    (native_aggregationFormulaDescriptor N 6 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
lemma uniform_rational_formula_one : UniformRationalFormulaFamily (fun _ : Word=>.one) := by
  let describe : Word × List ℕ → FormulaDescriptor:=fun q=>
    if q.2.isEmpty then (2,(0,[])) else (0,(0,[]))
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp (snd encBits (encList encNat))
  refine ⟨describe,(hNil.cond (const (encMid:=encFormulaDescriptor) (2,(0,([] : Word))))
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))).computableInPolyTime,?_⟩
  intro x path
  cases path <;> simp [describe,atPath,descriptor,child]
def unaryFormulaDescriptor (tag : ℕ)
    (describe : Word × List ℕ → FormulaDescriptor) (q : Word × List ℕ) : FormulaDescriptor :=
  aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1) describe q
lemma native_unaryFormulaDescriptor (tag : ℕ) (describe : Word × List ℕ → FormulaDescriptor)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (unaryFormulaDescriptor tag describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor :=
  native_aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1)
    describe (const 1) (fst encBits encNat) hDescribe
lemma uniform_rational_formula_neg (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.neg (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 3 describe,
    (native_unaryFormulaDescriptor 3 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
lemma uniform_rational_formula_inv (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.inv (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 4 describe,
    (native_unaryFormulaDescriptor 4 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_native_conditional (flag : Word → Bool)
    (hFlag : ComputableTidilyInPolyTime flag encBits encBool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (fun x=>if flag x then f x else g x) := by
  obtain ⟨df,hdf,hdf_spec⟩:=hF
  obtain ⟨dg,hdg,hdg_spec⟩:=hG
  refine ⟨fun q=>if flag q.1 then df q else dg q,?_,?_⟩
  · exact ((hFlag.comp (fst encBits (encList encNat))).cond hdf.tidy hdg.tidy).computableInPolyTime
  · intro x path
    by_cases h : flag x=true
    · simp only [h,ite_true,hdf_spec]
    · simp only [if_neg h,hdg_spec]
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_precompose
    (f : Word → ConstantFreeRationalFormula Word) (g : Word → Word)
    (hF : UniformRationalFormulaFamily f) (hG : ComputableTidilyInPolyTime g encBits encBits) :
    UniformRationalFormulaFamily (fun x=>f (g x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨fun q=>describe (g q.1,q.2),?_,?_⟩
  · exact (hd.tidy.comp ((hG.comp (fst encBits (encList encNat))).prod
      (snd encBits (encList encNat)))).computableInPolyTime
  · intro x path
    exact hSpec (g x) path
end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def differenceIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_differenceIndexWord :
    ComputableTidilyInPolyTime differenceIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
noncomputable def naturalConstantFormula (N : Word → ℕ) (x : Word) : ConstantFreeRationalFormula Word:=
  .sum (N x) (fun _=>.one)
lemma natural_constant_formula_uniform (N : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    UniformRationalFormulaFamily (naturalConstantFormula N) :=
  uniform_rational_formula_sum N (fun q : Word × ℕ=>q.1) (fun _=>.one)
    hN (fst encBits encNat) uniform_rational_formula_one
lemma natural_constant_formula_value (N : Word → ℕ) (x : Word) (values : Word → ℚ) :
    (naturalConstantFormula N x).eval values=(N x : ℚ) := by
  simp [naturalConstantFormula,eval]
lemma natural_constant_formula_depth (N : Word → ℕ) (x : Word) :
    (naturalConstantFormula N x).depth ≤ 1 := by
  simp [naturalConstantFormula,ConstantFreeRationalFormula.depth]
noncomputable def integerDifferenceBranch (u v : Word → ℕ) (z : Word) :
    ConstantFreeRationalFormula Word :=
  if ofBits (dropFrame z)=0 then naturalConstantFormula u (unframe z)
  else .neg (naturalConstantFormula v (unframe z))
noncomputable def integerDifferenceFormula (u v : Word → ℕ) (x : Word) :
    ConstantFreeRationalFormula Word :=
  .sum 2 (fun q=>integerDifferenceBranch u v (differenceIndexWord (x,q.val)))
lemma integer_difference_formula_uniform (u v : Word → ℕ)
    (hu : ComputableTidilyInPolyTime u encBits encNat)
    (hv : ComputableTidilyInPolyTime v encBits encNat) :
    UniformRationalFormulaFamily (integerDifferenceFormula u v) := by
  have hLeft:=natural_constant_formula_uniform (fun z=>u (unframe z))
    (hu.comp ComputableTidilyInPolyTime.unframe)
  have hRight:=uniform_rational_formula_neg (fun z=>naturalConstantFormula v (unframe z))
    (natural_constant_formula_uniform (fun z=>v (unframe z)) (hv.comp ComputableTidilyInPolyTime.unframe))
  have hBranch:=uniform_rational_formula_native_conditional
    (fun z=>decide (ofBits (dropFrame z)=0))
    (decide_eq' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0)) _ _ hLeft hRight
  have hBranch' : UniformRationalFormulaFamily (integerDifferenceBranch u v) := by
    change UniformRationalFormulaFamily (fun z=>if ofBits (dropFrame z)=0 then
      naturalConstantFormula u (unframe z) else .neg (naturalConstantFormula v (unframe z)))
    simpa only [decide_eq_true_eq,naturalConstantFormula] using hBranch
  exact uniform_rational_formula_sum (fun _ : Word=>2) differenceIndexWord
    (integerDifferenceBranch u v) (const 2) native_differenceIndexWord hBranch' 
lemma integer_difference_formula_value (u v : Word → ℕ) (x : Word) (values : Word → ℚ) :
    (integerDifferenceFormula u v x).eval values=(u x : ℚ)-(v x : ℚ) := by
  simp only [integerDifferenceFormula,eval,Fin.sum_univ_two,Fin.val_zero,Fin.val_one]
  have h0 : integerDifferenceBranch u v (differenceIndexWord (x,0))=naturalConstantFormula u x := by
    simp only [integerDifferenceBranch,differenceIndexWord,dropFrame_frame_append,
      unframe_frame_append,ofBits,Nat.foldr_bit_bits,ite_true]
  have h1 : integerDifferenceBranch u v (differenceIndexWord (x,1))=
      .neg (naturalConstantFormula v x) := by
    simp only [integerDifferenceBranch,differenceIndexWord,dropFrame_frame_append,
      unframe_frame_append,ofBits,Nat.foldr_bit_bits,Nat.one_ne_zero,ite_false]
  rw [h0,h1]
  simp only [eval,natural_constant_formula_value,sub_eq_add_neg]
lemma integer_difference_formula_depth (u v : Word → ℕ) (x : Word) :
    (integerDifferenceFormula u v x).depth ≤ 3 := by
  change (Finset.univ.sup (fun q : Fin 2=>
    (integerDifferenceBranch u v (differenceIndexWord (x,q.val))).depth))+1 ≤ 3
  apply Nat.add_le_add_right (Finset.sup_le _) 1
  intro q hq
  dsimp only [integerDifferenceBranch]
  split_ifs
  · exact (natural_constant_formula_depth _ _).trans (by omega)
  · exact Nat.add_le_add_right (natural_constant_formula_depth _ _) 1
noncomputable def differenceProductFormula (N : Word → ℕ) (u v : Word × ℕ → ℕ)
    (x : Word) : ConstantFreeRationalFormula Word :=
  .prod (N x) (fun q=>integerDifferenceFormula
    (fun z=>u (unframe z,ofBits (dropFrame z)))
    (fun z=>v (unframe z,ofBits (dropFrame z))) (differenceIndexWord (x,q.val)))
lemma difference_product_formula_uniform (N : Word → ℕ) (u v : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hu : ComputableTidilyInPolyTime u (encPair encBits encNat) encNat)
    (hv : ComputableTidilyInPolyTime v (encPair encBits encNat) encNat) :
    UniformRationalFormulaFamily (differenceProductFormula N u v) := by
  have hInput:=ComputableTidilyInPolyTime.unframe.prod
    (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
  exact uniform_rational_formula_prod N differenceIndexWord _ hN native_differenceIndexWord
    (integer_difference_formula_uniform _ _ (hu.comp hInput) (hv.comp hInput))
lemma difference_product_formula_value (N : Word → ℕ) (u v : Word × ℕ → ℕ)
    (x : Word) (values : Word → ℚ) :
    (differenceProductFormula N u v x).eval values=
      ∏ q : Fin (N x),((u (x,q.val) : ℚ)-(v (x,q.val) : ℚ)) := by
  simp only [differenceProductFormula,eval,integer_difference_formula_value,differenceIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
lemma difference_product_formula_depth (N : Word → ℕ) (u v : Word × ℕ → ℕ) (x : Word) :
    (differenceProductFormula N u v x).depth ≤ 4 := by
  change (Finset.univ.sup (fun q : Fin (N x)=>
    (integerDifferenceFormula _ _ (differenceIndexWord (x,q.val))).depth))+1 ≤ 4
  exact Nat.add_le_add_right (Finset.sup_le (fun q hq=>integer_difference_formula_depth _ _ _)) 1
end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def nativePowerConstantFormula (a E : Word → ℕ) (x : Word) :
    ConstantFreeRationalFormula Word:=.prod (E x) (fun _=>naturalConstantFormula a x)
lemma native_power_constant_formula_uniform (a E : Word → ℕ)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    UniformRationalFormulaFamily (nativePowerConstantFormula a E) :=
  uniform_rational_formula_prod E (fun q : Word × ℕ=>q.1) (naturalConstantFormula a)
    hE (fst encBits encNat) (natural_constant_formula_uniform a ha)
lemma native_power_constant_formula_value (a E : Word → ℕ) (x : Word) (v : Word → ℚ) :
    (nativePowerConstantFormula a E x).eval v=(a x : ℚ)^(E x) := by
  simp only [nativePowerConstantFormula,eval,natural_constant_formula_value,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
lemma native_power_constant_formula_depth (a E : Word → ℕ) (x : Word) :
    (nativePowerConstantFormula a E x).depth ≤ 2 := by
  change Finset.univ.sup (fun _ : Fin (E x)=>(naturalConstantFormula a x).depth)+1 ≤ 2
  exact Nat.add_le_add_right (Finset.sup_le (fun _ _=>natural_constant_formula_depth a x)) 1
noncomputable def signedNativeConstantFormula (sign : Word → Bool) (mag : Word → ℕ) (x : Word) :
    ConstantFreeRationalFormula Word:=
  if sign x then .neg (naturalConstantFormula mag x) else naturalConstantFormula mag x
lemma signed_native_constant_formula_uniform (sign : Word → Bool) (mag : Word → ℕ)
    (hs : ComputableTidilyInPolyTime sign encBits encBool)
    (hm : ComputableTidilyInPolyTime mag encBits encNat) :
    UniformRationalFormulaFamily (signedNativeConstantFormula sign mag) :=
  uniform_rational_formula_native_conditional sign hs _ _
    (uniform_rational_formula_neg _ (natural_constant_formula_uniform mag hm))
    (natural_constant_formula_uniform mag hm)
lemma signed_native_constant_formula_value (sign : Word → Bool) (mag : Word → ℕ)
    (x : Word) (v : Word → ℚ) :
    (signedNativeConstantFormula sign mag x).eval v=
      if sign x then -(mag x : ℚ) else (mag x : ℚ) := by
  unfold signedNativeConstantFormula
  split_ifs <;> simp only [eval,natural_constant_formula_value]
lemma signed_native_constant_formula_depth (sign : Word → Bool) (mag : Word → ℕ) (x : Word) :
    (signedNativeConstantFormula sign mag x).depth ≤ 2 := by
  unfold signedNativeConstantFormula
  split_ifs
  · exact Nat.add_le_add_right (natural_constant_formula_depth mag x) 1
  · exact (natural_constant_formula_depth mag x).trans (by omega)
end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def maskedRationalFormula (flag : Word → Bool)
    (f : Word → ConstantFreeRationalFormula Word) (x : Word) : ConstantFreeRationalFormula Word:=
  if flag x then f x else naturalConstantFormula (fun _=>0) x
lemma masked_rational_formula_uniform (flag : Word → Bool)
    (f : Word → ConstantFreeRationalFormula Word)
    (hFlag : ComputableTidilyInPolyTime flag encBits encBool)
    (hf : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (maskedRationalFormula flag f) :=
  uniform_rational_formula_native_conditional flag hFlag _ _ hf
    (natural_constant_formula_uniform (fun _=>0) (const 0))
lemma masked_rational_formula_value (flag : Word → Bool)
    (f : Word → ConstantFreeRationalFormula Word) (x : Word) (v : Word → ℚ) :
    (maskedRationalFormula flag f x).eval v=if flag x then (f x).eval v else 0 := by
  unfold maskedRationalFormula
  split_ifs <;> simp only [natural_constant_formula_value,Nat.cast_zero]
lemma masked_rational_formula_depth (flag : Word → Bool)
    (f : Word → ConstantFreeRationalFormula Word) (D : ℕ) (hD : 1 ≤ D)
    (hf : ∀ x,(f x).depth ≤ D) (x : Word) :
    (maskedRationalFormula flag f x).depth ≤ D := by
  unfold maskedRationalFormula
  split_ifs
  · exact hf x
  · exact (natural_constant_formula_depth _ _).trans hD
end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def binaryRationalBranch
    (f g : Word → ConstantFreeRationalFormula Word) (z : Word) :
    ConstantFreeRationalFormula Word :=
  if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z)
noncomputable def binaryRationalFormula (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    ConstantFreeRationalFormula Word :=
  if prod then .prod 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
  else .sum 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
lemma binary_rational_formula_uniform (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (binaryRationalFormula prod f g) := by
  have hb:=uniform_rational_formula_native_conditional
    (fun z=>decide (ofBits (dropFrame z)=0))
    (decide_eq' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0)) _ _
    (uniform_rational_formula_precompose _ unframe hF ComputableTidilyInPolyTime.unframe)
    (uniform_rational_formula_precompose _ unframe hG ComputableTidilyInPolyTime.unframe)
  have hb' : UniformRationalFormulaFamily (binaryRationalBranch f g) := by
    change UniformRationalFormulaFamily (fun z=>if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z))
    simpa only [decide_eq_true_eq] using hb
  cases prod
  · exact uniform_rational_formula_sum (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
  · exact uniform_rational_formula_prod (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
lemma binary_rational_branch_zero (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,0))=f x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,ite_true]
lemma binary_rational_branch_one (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,1))=g x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,Nat.one_ne_zero,ite_false]
lemma binary_rational_formula_add_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula false f g x).eval v=(f x).eval v+(g x).eval v := by
  simp only [binaryRationalFormula,Bool.false_eq_true,ite_false,eval,Fin.sum_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_mul_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula true f g x).eval v=(f x).eval v*(g x).eval v := by
  simp only [binaryRationalFormula,ite_true,eval,Fin.prod_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_depth (prod : Bool) (f g : Word → ConstantFreeRationalFormula Word)
    (D : ℕ) (hf : ∀ x,(f x).depth ≤ D) (hg : ∀ x,(g x).depth ≤ D) (x : Word) :
    (binaryRationalFormula prod f g x).depth ≤ D+1 := by
  have hBranch : ∀ z,(binaryRationalBranch f g z).depth ≤ D := by
    intro z
    dsimp only [binaryRationalBranch]
    split_ifs
    · exact hf _
    · exact hg _
  have hh : Finset.univ.sup (fun i : Fin 2=>
      (binaryRationalBranch f g (differenceIndexWord (x,i.val))).depth)+1 ≤ D+1 :=
    Nat.add_le_add_right (Finset.sup_le (fun i hi=>hBranch _)) 1
  cases prod <;> exact hh
end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def nativeInputFormulaDescriptor (source : Word → Word) (q : Word × List ℕ) : FormulaDescriptor :=
  if q.2.isEmpty then (1,(0,source q.1)) else (0,(0,[]))
lemma uniform_native_input_formula (source : Word → Word)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    UniformRationalFormulaFamily (fun x=>.input (source x)) := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp
  have hRoot:=(const (encMid:=encNat) 1).prod
    ((const (encMid:=encNat) 0).prod (hSource.comp hx))
  have hDesc:=hNil.cond hRoot (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))
  refine ⟨nativeInputFormulaDescriptor source,hDesc.computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>simp [nativeInputFormulaDescriptor,atPath,child,descriptor]
end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def coefficientSubtractFormula (f g : Word → ConstantFreeRationalFormula Word) :
    Word → ConstantFreeRationalFormula Word:=binaryRationalFormula false f (fun x=>.neg (g x))
lemma coefficient_subtract_formula_uniform (f g : Word → ConstantFreeRationalFormula Word)
    (hf : UniformRationalFormulaFamily f) (hg : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (coefficientSubtractFormula f g):=
  binary_rational_formula_uniform false _ _ hf (uniform_rational_formula_neg _ hg)
lemma coefficient_subtract_formula_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (coefficientSubtractFormula f g x).eval v=(f x).eval v-(g x).eval v := by
  simp only [coefficientSubtractFormula,binary_rational_formula_add_value,eval,sub_eq_add_neg]
noncomputable def coefficientScalarFormula (P : ResultantCoefficientData) (I : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word:=
  signedNativeConstantFormula (fun x=>(P.scalar (x,I x)).1) (fun x=>(P.scalar (x,I x)).2)
lemma coefficient_scalar_formula_uniform (P : ResultantCoefficientData) (I : Word → ℕ)
    (hP : ResultantCoefficientDataNative P) (hI : ComputableTidilyInPolyTime I encBits encNat) :
    UniformRationalFormulaFamily (coefficientScalarFormula P I) := by
  have hValue:=hP.scalar_native.comp ((id' (encIn:=encBits)).prod hI)
  exact signed_native_constant_formula_uniform _ _ hValue.fst' hValue.snd'
noncomputable def coefficientGraphFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  coefficientSubtractFormula
    (maskedRationalFormula (coefficientGraphVariableFlag P) (fun _=>.one))
    (maskedRationalFormula (coefficientGraphCoefficientFlag P) (fun x=>.input (P.coefficient x)))
noncomputable def coefficientLineFirstFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  coefficientSubtractFormula
    (maskedRationalFormula (coefficientLineVariableFlag P) (fun _=>.one))
    (maskedRationalFormula (coefficientLineProjectionFlag P) (coefficientScalarFormula P (coefficientLineIndex P)))
noncomputable def coefficientLineDirectionFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  maskedRationalFormula (coefficientLineDirectionFlag P)
    (binaryRationalFormula true (coefficientScalarFormula P (fun x=>P.n x+coefficientLineIndex P x))
      (nativePowerConstantFormula P.gridPoint (fun x=>P.outerBase x*P.outerBase x)))
noncomputable def coefficientLineFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  coefficientSubtractFormula (coefficientLineFirstFormula P) (coefficientLineDirectionFormula P)
noncomputable def coefficientAffineFormula (P : ResultantCoefficientData) (x : Word) : ConstantFreeRationalFormula Word:=
  if coefficientGraphFlag P x then coefficientGraphFormula P x else coefficientLineFormula P x
noncomputable def coefficientPerturbedFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  binaryRationalFormula false (maskedRationalFormula (coefficientHomogenizingFlag P) (coefficientAffineFormula P))
    (maskedRationalFormula (coefficientPerturbationFlag P) (naturalConstantFormula P.gridPoint))

def coefficientTermIndex (z : Word) : ℕ:=ofBits (dropFrame z)
lemma coefficient_term_index_native : ComputableTidilyInPolyTime coefficientTermIndex encBits encNat:=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
noncomputable def coefficientLinearBranch (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  let Q:=pullCoefficientData P unframe
  maskedRationalFormula (coefficientLinearFlag Q coefficientTermIndex)
    (coefficientScalarFormula Q (fun z=>Q.n z+Q.n z+coefficientTermIndex z))
noncomputable def coefficientQuadraticBranch (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  let Q:=pullCoefficientData P unframe
  maskedRationalFormula (coefficientQuadraticFlag Q coefficientTermIndex)
    (nativePowerConstantFormula Q.gridPoint (fun z=>Q.outerBase z*(coefficientTermIndex z+1)))
noncomputable def coefficientLinearSum (P : ResultantCoefficientData) (x : Word) : ConstantFreeRationalFormula Word:=
  .sum (P.n x+1) (fun j=>coefficientLinearBranch P (differenceIndexWord (x,j.val)))
noncomputable def coefficientQuadraticSum (P : ResultantCoefficientData) (x : Word) : ConstantFreeRationalFormula Word:=
  .sum (coefficientAffineCount P x) (fun j=>coefficientQuadraticBranch P (differenceIndexWord (x,j.val)))
noncomputable def coefficientLeadingFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  maskedRationalFormula (coefficientLeadingFlag P)
    (nativePowerConstantFormula P.gridPoint (fun x=>P.outerBase x*P.outerBase x*P.outerBase x))
noncomputable def coefficientSeparatingFormula (P : ResultantCoefficientData) : Word → ConstantFreeRationalFormula Word:=
  binaryRationalFormula false (coefficientSubtractFormula (coefficientLeadingFormula P) (coefficientLinearSum P))
    (coefficientQuadraticSum P)
noncomputable def resultantInputCoefficientFormula (P : ResultantCoefficientData) (x : Word) : ConstantFreeRationalFormula Word:=
  if coefficientLastFlag P x then coefficientSeparatingFormula P x else coefficientPerturbedFormula P x

lemma coefficient_graph_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientGraphFormula P):=
  coefficient_subtract_formula_uniform _ _
    (masked_rational_formula_uniform _ _ (coefficient_graph_variable_flag_native P hP) uniform_rational_formula_one)
    (masked_rational_formula_uniform _ _ (coefficient_graph_coefficient_flag_native P hP)
      (uniform_native_input_formula P.coefficient hP.coefficient_native))
lemma coefficient_line_first_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLineFirstFormula P):=
  coefficient_subtract_formula_uniform _ _
    (masked_rational_formula_uniform _ _ (coefficient_line_variable_flag_native P hP) uniform_rational_formula_one)
    (masked_rational_formula_uniform _ _ (coefficient_line_projection_flag_native P hP)
      (coefficient_scalar_formula_uniform P _ hP (coefficient_line_index_native P hP)))
lemma coefficient_line_direction_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLineDirectionFormula P):=
  masked_rational_formula_uniform _ _ (coefficient_line_direction_flag_native P hP)
    (binary_rational_formula_uniform true _ _
      (coefficient_scalar_formula_uniform P _ hP (binary_add' hP.n_native (coefficient_line_index_native P hP)))
      (native_power_constant_formula_uniform _ _ hP.gridPoint_native
        (binary_mul' hP.outerBase_native hP.outerBase_native)))
lemma coefficient_line_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLineFormula P):=
  coefficient_subtract_formula_uniform _ _ (coefficient_line_first_formula_uniform P hP)
    (coefficient_line_direction_formula_uniform P hP)
lemma coefficient_affine_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientAffineFormula P):=
  uniform_rational_formula_native_conditional _ (coefficient_graph_flag_native P hP) _ _
    (coefficient_graph_formula_uniform P hP) (coefficient_line_formula_uniform P hP)
lemma coefficient_perturbed_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientPerturbedFormula P):=
  binary_rational_formula_uniform false _ _
    (masked_rational_formula_uniform _ _ (coefficient_homogenizing_flag_native P hP)
      (coefficient_affine_formula_uniform P hP))
    (masked_rational_formula_uniform _ _ (coefficient_perturbation_flag_native P hP)
      (natural_constant_formula_uniform P.gridPoint hP.gridPoint_native))
lemma coefficient_linear_branch_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLinearBranch P) := by
  let Q:=pullCoefficientData P unframe
  have hQ:=pull_coefficient_data_native P unframe hP ComputableTidilyInPolyTime.unframe
  exact masked_rational_formula_uniform _ _ (coefficient_linear_flag_native Q _ hQ coefficient_term_index_native)
    (coefficient_scalar_formula_uniform Q _ hQ
      (binary_add' (binary_add' hQ.n_native hQ.n_native) coefficient_term_index_native))
lemma coefficient_quadratic_branch_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientQuadraticBranch P) := by
  let Q:=pullCoefficientData P unframe
  have hQ:=pull_coefficient_data_native P unframe hP ComputableTidilyInPolyTime.unframe
  exact masked_rational_formula_uniform _ _ (coefficient_quadratic_flag_native Q _ hQ coefficient_term_index_native)
    (native_power_constant_formula_uniform _ _ hQ.gridPoint_native
      (binary_mul' hQ.outerBase_native (binary_add' coefficient_term_index_native (const 1))))
lemma coefficient_linear_sum_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLinearSum P):=
  uniform_rational_formula_sum (fun x=>P.n x+1) differenceIndexWord (coefficientLinearBranch P)
    (binary_add' hP.n_native (const 1)) native_differenceIndexWord (coefficient_linear_branch_uniform P hP)
lemma coefficient_quadratic_sum_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientQuadraticSum P):=
  uniform_rational_formula_sum (coefficientAffineCount P) differenceIndexWord (coefficientQuadraticBranch P)
    (coefficient_affine_count_native P hP) native_differenceIndexWord (coefficient_quadratic_branch_uniform P hP)
lemma coefficient_leading_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientLeadingFormula P):=
  masked_rational_formula_uniform _ _ (coefficient_leading_flag_native P hP)
    (native_power_constant_formula_uniform _ _ hP.gridPoint_native
      (binary_mul' (binary_mul' hP.outerBase_native hP.outerBase_native) hP.outerBase_native))
lemma coefficient_separating_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (coefficientSeparatingFormula P):=
  binary_rational_formula_uniform false _ _
    (coefficient_subtract_formula_uniform _ _ (coefficient_leading_formula_uniform P hP) (coefficient_linear_sum_uniform P hP))
    (coefficient_quadratic_sum_uniform P hP)
lemma resultant_input_coefficient_formula_uniform (P : ResultantCoefficientData) (hP : ResultantCoefficientDataNative P) :
    UniformRationalFormulaFamily (resultantInputCoefficientFormula P):=
  uniform_rational_formula_native_conditional _ (coefficient_last_flag_native P hP) _ _
    (coefficient_separating_formula_uniform P hP) (coefficient_perturbed_formula_uniform P hP)
end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula
noncomputable def coefficientSignedValue (P : ResultantCoefficientData) (x : Word) (i : ℕ) : ℚ:=
  if (P.scalar (x,i)).1 then -((P.scalar (x,i)).2 : ℚ) else ((P.scalar (x,i)).2 : ℚ)
lemma coefficient_scalar_formula_value (P : ResultantCoefficientData) (I : Word → ℕ) (x : Word) (v : Word → ℚ) :
    (coefficientScalarFormula P I x).eval v=coefficientSignedValue P x (I x) :=
  signed_native_constant_formula_value _ _ x v
noncomputable def coefficientGraphValue (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) : ℚ:=
  (if coefficientGraphVariableFlag P x then 1 else 0)-
    (if coefficientGraphCoefficientFlag P x then v (P.coefficient x) else 0)
noncomputable def coefficientLineValue (P : ResultantCoefficientData) (x : Word) : ℚ:=
  ((if coefficientLineVariableFlag P x then 1 else 0)-
    (if coefficientLineProjectionFlag P x then coefficientSignedValue P x (coefficientLineIndex P x) else 0))-
  (if coefficientLineDirectionFlag P x then
    coefficientSignedValue P x (P.n x+coefficientLineIndex P x)*
      (P.gridPoint x : ℚ)^(P.outerBase x*P.outerBase x) else 0)
noncomputable def coefficientAffineValue (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) : ℚ:=
  if coefficientGraphFlag P x then coefficientGraphValue P x v else coefficientLineValue P x
noncomputable def coefficientLinearValue (P : ResultantCoefficientData) (x : Word) (j : ℕ) : ℚ:=
  if coefficientLinearFlag (pullCoefficientData P unframe) coefficientTermIndex (differenceIndexWord (x,j)) then
    coefficientSignedValue P x (P.n x+P.n x+j) else 0
noncomputable def coefficientQuadraticValue (P : ResultantCoefficientData) (x : Word) (j : ℕ) : ℚ:=
  if coefficientQuadraticFlag (pullCoefficientData P unframe) coefficientTermIndex (differenceIndexWord (x,j)) then
    (P.gridPoint x : ℚ)^(P.outerBase x*(j+1)) else 0
noncomputable def coefficientSeparatingValue (P : ResultantCoefficientData) (x : Word) : ℚ:=
  ((if coefficientLeadingFlag P x then (P.gridPoint x : ℚ)^(P.outerBase x*P.outerBase x*P.outerBase x) else 0)-
    ∑ j : Fin (P.n x+1),coefficientLinearValue P x j.val)+
    ∑ j : Fin (coefficientAffineCount P x),coefficientQuadraticValue P x j.val
noncomputable def coefficientPerturbedValue (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) : ℚ:=
  (if coefficientHomogenizingFlag P x then coefficientAffineValue P x v else 0)+
    (if coefficientPerturbationFlag P x then (P.gridPoint x : ℚ) else 0)
noncomputable def resultantInputCoefficientValue (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) : ℚ:=
  if coefficientLastFlag P x then coefficientSeparatingValue P x else coefficientPerturbedValue P x v
lemma coefficient_graph_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (coefficientGraphFormula P x).eval v=coefficientGraphValue P x v := by
  simp only [coefficientGraphFormula,coefficient_subtract_formula_value,masked_rational_formula_value,
    eval,coefficientGraphValue]
lemma coefficient_line_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (coefficientLineFormula P x).eval v=coefficientLineValue P x := by
  simp only [coefficientLineFormula,coefficientLineFirstFormula,coefficientLineDirectionFormula,
    coefficient_subtract_formula_value,masked_rational_formula_value,binary_rational_formula_mul_value,
    coefficient_scalar_formula_value,native_power_constant_formula_value,eval,coefficientLineValue]
lemma coefficient_affine_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (coefficientAffineFormula P x).eval v=coefficientAffineValue P x v := by
  unfold coefficientAffineFormula coefficientAffineValue
  split_ifs
  · exact coefficient_graph_formula_value P x v
  · exact coefficient_line_formula_value P x v
lemma coefficient_perturbed_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (coefficientPerturbedFormula P x).eval v=coefficientPerturbedValue P x v := by
  simp only [coefficientPerturbedFormula,binary_rational_formula_add_value,masked_rational_formula_value,
    coefficient_affine_formula_value,natural_constant_formula_value,coefficientPerturbedValue]
lemma coefficient_linear_branch_value (P : ResultantCoefficientData) (x : Word) (j : ℕ) (v : Word → ℚ) :
    (coefficientLinearBranch P (differenceIndexWord (x,j))).eval v=coefficientLinearValue P x j := by
  simp only [coefficientLinearBranch,masked_rational_formula_value,coefficient_scalar_formula_value,
    coefficientLinearValue,coefficientSignedValue,pullCoefficientData,coefficientTermIndex,
    Function.comp_apply,Function.comp_def,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rfl
lemma coefficient_quadratic_branch_value (P : ResultantCoefficientData) (x : Word) (j : ℕ) (v : Word → ℚ) :
    (coefficientQuadraticBranch P (differenceIndexWord (x,j))).eval v=coefficientQuadraticValue P x j := by
  simp only [coefficientQuadraticBranch,masked_rational_formula_value,native_power_constant_formula_value,
    coefficientQuadraticValue,pullCoefficientData,coefficientTermIndex,Function.comp_apply,
    Function.comp_def,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rfl
lemma coefficient_separating_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (coefficientSeparatingFormula P x).eval v=coefficientSeparatingValue P x := by
  simp only [coefficientSeparatingFormula,binary_rational_formula_add_value,coefficient_subtract_formula_value,
    coefficientLeadingFormula,masked_rational_formula_value,native_power_constant_formula_value,
    coefficientLinearSum,coefficientQuadraticSum,eval,coefficient_linear_branch_value,
    coefficient_quadratic_branch_value,coefficientSeparatingValue]
lemma resultant_input_coefficient_formula_value (P : ResultantCoefficientData) (x : Word) (v : Word → ℚ) :
    (resultantInputCoefficientFormula P x).eval v=resultantInputCoefficientValue P x v := by
  unfold resultantInputCoefficientFormula resultantInputCoefficientValue
  split_ifs
  · exact coefficient_separating_formula_value P x v
  · exact coefficient_perturbed_formula_value P x v
end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
noncomputable def generatorParameterPolynomial (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (j : ℕ) : Polynomial ℚ :=
  ∑ i : Fin (b x),Polynomial.monomial i.val (coefficientSignedValue P x (j*b x+i.val))
lemma generator_parameter_polynomial_coeff (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (j r : ℕ) :
    (generatorParameterPolynomial P b x j).coeff r =
      if r < b x then coefficientSignedValue P x (j*b x+r) else 0 := by
  classical
  simp only [generatorParameterPolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial]
  by_cases hr : r < b x
  · rw [if_pos hr]
    let ir : Fin (b x) := ⟨r,hr⟩
    rw [Finset.sum_eq_single ir]
    · simp [ir]
    · intro i hi hne
      have hv : i.val ≠ r := fun h => hne (Fin.ext h)
      simp [hv,Ne.symm hv]
    · simp
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro i hi
    have hv : i.val ≠ r := by intro h;have := i.isLt;omega
    simp [hv,Ne.symm hv]
lemma generator_scalar_value_eq_parameter_coeff (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (j : ℕ) :
    coefficientSignedValue (generatorCoefficientScalarData P b) x j =
      (generatorParameterPolynomial P b x j).coeff (generatorCoefficientIndex P x) := by
  rw [generator_parameter_polynomial_coeff]
  by_cases hr : generatorCoefficientIndex P x < b x <;>
    simp [coefficientSignedValue,generatorCoefficientScalarData,hr]
end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Classical in
noncomputable def sampleBasisPolynomial (K : Type) [CommRing K]
    (xs : List ℤ) (b j : ℕ) : Polynomial K :=
  Polynomial.ofFn b (fun r => (((xs[j*b+r.val]?).getD 0) : K))
lemma sample_basis_polynomial_coeff (K : Type) [CommRing K]
    (xs : List ℤ) (b j r : ℕ) :
    (sampleBasisPolynomial K xs b j).coeff r =
      if r < b then (((xs[j*b+r]?).getD 0) : K) else 0 := by
  classical
  unfold sampleBasisPolynomial
  by_cases hr : r < b
  · rw [if_pos hr,Polynomial.ofFn_coeff_eq_val_of_lt (n:=b) (i:=r) _ hr]
  · rw [if_neg hr,Polynomial.ofFn_coeff_eq_zero_of_ge (n:=b) (i:=r) _ (by omega)]
lemma sample_basis_polynomial_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) (xs : List ℤ) (b j : ℕ) :
    Polynomial.map phi (sampleBasisPolynomial R xs b j) = sampleBasisPolynomial S xs b j := by
  ext r
  rw [Polynomial.coeff_map,sample_basis_polynomial_coeff,sample_basis_polynomial_coeff]
  split_ifs <;> simp
lemma generator_signed_integer_value (z : ℤ) :
    (if decide (z<0) then -(z.natAbs : ℚ) else (z.natAbs : ℚ)) = (z : ℚ) := by
  simp only [decide_eq_true_eq]
  by_cases hz : z < 0
  · rw [if_pos hz]
    exact_mod_cast (Int.eq_neg_natAbs_of_nonpos hz.le).symm
  · rw [if_neg hz]
    have h : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by omega : 0 ≤ z)
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℚ)) h
lemma generator_parameter_polynomial_eq_sample (P : ResultantCoefficientData) (b : Word → ℕ)
    (x : Word) (xs : List ℤ) (B : ℕ) (hb : b x = B)
    (hScalar : ∀ j : ℕ,P.scalar (x,j) =
      (decide (((xs[j]?).getD 0)<0),((xs[j]?).getD 0).natAbs)) (j : ℕ) :
    generatorParameterPolynomial P b x j = sampleBasisPolynomial ℚ xs B j := by
  ext r
  rw [generator_parameter_polynomial_coeff,sample_basis_polynomial_coeff,hb]
  by_cases hr : r < B
  · rw [if_pos hr,if_pos hr]
    unfold coefficientSignedValue
    rw [hScalar]
    exact generator_signed_integer_value _
  · rw [if_neg hr,if_neg hr]
end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) {n : ℕ} (p : MvPolynomial (Fin n) (Polynomial R)) :
    MvPolynomial.map phi (flattenPolynomialParameter p) =
      flattenPolynomialParameter (MvPolynomial.map (Polynomial.mapRingHom phi) p) := by
  classical
  ext e
  obtain ⟨u,r,he⟩ : ∃ (u : Fin n →₀ ℕ) (r : ℕ),e=u.cons r :=
    ⟨e.tail,e 0,(Finsupp.cons_tail e).symm⟩
  subst e
  rw [MvPolynomial.coeff_map,flatten_polynomial_parameter_coeff,
    flatten_polynomial_parameter_coeff,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
lemma generator_basis_auxiliary_form_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) {n : ℕ} (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (xs : List ℤ) (b : ℕ) (d : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1)+1)) :
    let paramsR := sampleBasisPolynomial R xs b
    let paramsS := sampleBasisPolynomial S xs b
    let formsR : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial R)) :=
      Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => paramsR (n+n+j.val)))
        (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j))
          (fun j => paramsR j.val) (fun j => paramsR (n+j.val)) d)
    let formsS : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial S)) :=
      Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => paramsS (n+n+j.val)))
        (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (MvPolynomial.map phi (F j)))
          (fun j => paramsS j.val) (fun j => paramsS (n+j.val)) d)
    MvPolynomial.map (MvPolynomial.map (Polynomial.mapRingHom phi)) (formsR i) = formsS i := by
  classical
  dsimp only
  have hComp : (Polynomial.mapRingHom phi).comp (Polynomial.C : R →+* Polynomial R) =
      (Polynomial.C : S →+* Polynomial S).comp phi := by
    ext a
    simp
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,auxiliaryHForm_map,Polynomial.coe_mapRingHom,sample_basis_polynomial_map]
  · simp only [Fin.lastCases_castSucc,auxiliaryPerturbedEquation_map,
      Polynomial.coe_mapRingHom,sample_basis_polynomial_map,MvPolynomial.map_map,hComp]
end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma finite_polynomial_parameter_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) {n : ℕ} (p : MvPolynomial (Fin (n+1)) R) :
    MvPolynomial.map (Polynomial.mapRingHom phi) (finitePolynomialCoefficientEquiv R n p)=
      finitePolynomialCoefficientEquiv S n (MvPolynomial.map phi p) := by
  ext e g
  rw [MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
    finite_polynomial_coefficient_equiv_coeff,finite_polynomial_coefficient_equiv_coeff,
    MvPolynomial.coeff_map]
end APSCounting893.Main
end Component_47

section Component_48
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma parametric_integer_resultant_map {K : Type} [CommRing K] {r : ℕ}
    (H : Fin (r+1) → MvPolynomial (Fin (r+1)) ℤ) (B D : ℕ) :
    MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom K))
      (auxiliaryResultant (fun j => finitePolynomialCoefficientEquiv ℤ r (H j))
        (fun j : Fin r => Polynomial.X^(B^(j.val+1)))
        (fun j : Fin r => Polynomial.X^(B^(r+j.val+1)))
        (fun j : Fin (r+1) => Polynomial.X^(B^(r+r+j.val+1))) (fun _ => D))=
    auxiliaryResultant (fun j => finitePolynomialCoefficientEquiv K r (MvPolynomial.map (Int.castRingHom K) (H j)))
        (fun j : Fin r => Polynomial.X^(B^(j.val+1)))
        (fun j : Fin r => Polynomial.X^(B^(r+j.val+1)))
        (fun j : Fin (r+1) => Polynomial.X^(B^(r+r+j.val+1))) (fun _ => D) := by
  rw [auxiliaryResultant_map]
  simp only [finite_polynomial_parameter_map,Polynomial.coe_mapRingHom,Polynomial.map_pow,Polynomial.map_X]
lemma parametric_prime_circuit_criterion (p : ℕ) (hp : p.Prime) {r : ℕ}
    (C : ArithmeticCircuit (r+1)) (hOutput : C.outputs.length=r+1)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (H : Fin (r+1) → MvPolynomial (Fin (r+1)) ℤ)
    (hHQ : ∀ j,MvPolynomial.map (Int.castRingHom ℚ) (H j)=
      circuitPolynomials .rational C (Fin.cast hOutput.symm j))
    (hHK : ∀ j,MvPolynomial.map (Int.castRingHom (primeCoefficientPresentation p hp).Field) (H j)=
      circuitPolynomials (primeCoefficientPresentation p hp) C (Fin.cast hOutput.symm j))
    (hn : 0<r) (B : ℕ)
    (hB : (2^(C.gates.length+1)+(r+(r+1))+2)*
      (∑ i : Fin (r+(r+1)+1),∏ j∈Finset.univ.erase i,
        Fin.lastCases 2 (fun _ : Fin (r+(r+1)) => 2^(C.gates.length+1)) j)<B) :
    let K := (primeCoefficientPresentation p hp).Field
    let E := FractionRing (Polynomial K)
    let F := fun j : Fin (r+1) => finitePolynomialCoefficientEquiv K r
      (circuitPolynomials (primeCoefficientPresentation p hp) C (Fin.cast hOutput.symm j))
    RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map (algebraMap E (AlgebraicClosure E))
      (MvPolynomial.map (algebraMap (Polynomial K) E) (F j))))=((r : ℕ∞) : WithBot ℕ∞) →
    (((0 : Affine (AlgebraicClosure E) (r+1))∈imageClosure (fun j =>
      MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map (algebraMap (Polynomial K) E) (F j)))) ↔
    MvPolynomial.eval (fun _ : Fin 4 => (0:Polynomial K)) (nestedTrailing [0,1,2]
      (MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom K))
        (auxiliaryResultant (fun j => finitePolynomialCoefficientEquiv ℤ r (H j))
          (fun j : Fin r => Polynomial.X^(B^(j.val+1)))
          (fun j : Fin r => Polynomial.X^(B^(r+j.val+1)))
          (fun j : Fin (r+1) => Polynomial.X^(B^(r+r+j.val+1))) (fun _ => 2^(C.gates.length+1)))))=0) := by
  let K := (primeCoefficientPresentation p hp).Field
  let E := FractionRing (Polynomial K)
  let F := fun j : Fin (r+1) => finitePolynomialCoefficientEquiv K r
    (circuitPolynomials (primeCoefficientPresentation p hp) C (Fin.cast hOutput.symm j))
  let D := 2^(C.gates.length+1)
  dsimp only
  change RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map (algebraMap E (AlgebraicClosure E))
    (MvPolynomial.map (algebraMap (Polynomial K) E) (F j))))=((r : ℕ∞) : WithBot ℕ∞) → _
  intro hDim
  letI := coefficient_presentation_parameter_fraction_countable (primeCoefficientPresentation p hp)
  have hHD := parametric_circuit_integer_lift_degrees C hOutput hValid hNoDiv H hHQ
  have hKDegree (j : Fin (r+1)) :
      (circuitPolynomials (primeCoefficientPresentation p hp) C (Fin.cast hOutput.symm j)).totalDegree≤D := by
    rw [←hHK j]
    exact (coefficientMap_totalDegree_le _ _).trans (hHD j)
  have hA (j : Fin (r+1)) (e : Fin r →₀ ℕ) : ((F j).coeff e).natDegree≤D :=
    (finite_polynomial_parameter_coefficient_degree _ e).trans (hKDegree j)
  have hFDegree (j : Fin (r+1)) : (MvPolynomial.map (algebraMap (Polynomial K) E) (F j)).totalDegree≤D :=
    (coefficientMap_totalDegree_le _ _).trans
      ((finite_polynomial_parameter_source_degree _).trans (hKDegree j))
  have hD : 2≤D := by
    dsimp only [D]
    have h := Nat.pow_le_pow_right (n:=2) (by omega) (by omega : 1≤C.gates.length+1)
    simpa using h
  have h := parametric_auxiliary_resultant_aps_criterion K E (algebraMap (Polynomial K) E)
    (IsFractionRing.injective (Polynomial K) E) F D D B hA hn hD hFDegree hDim hB
  rw [parametric_integer_resultant_map]
  have hF : (fun j => finitePolynomialCoefficientEquiv K r (MvPolynomial.map (Int.castRingHom K) (H j)))=F := by
    funext j
    rw [hHK j]
  rw [hF]
  exact h
end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n<w.length then some (n,w.drop (n+1)) else none

lemma fastUnaryPrefix_eq_readUnary (w : Word) : fastUnaryPrefix w=readUnary w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [fastUnaryPrefix,readUnary]
    | true =>
      unfold fastUnaryPrefix at ih ⊢
      simp only [List.idxOf_cons_ne w (show (true:Bool)≠false by decide),List.length_cons]
      rw [readUnary,←ih]
      by_cases h : w.idxOf false<w.length
      · simp [h,List.drop_succ_cons]
      · simp [h,List.drop_succ_cons]

lemma native_fastUnaryPrefix :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime fastUnaryPrefix Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlist := bitsToList
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hidx : ComputableTidilyInPolyTime (fun w : Word=>w.idxOf false) encBits encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlen : ComputableTidilyInPolyTime (fun w : Word=>w.length) encBits encUnary:=length_bits
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hnext := unary_add.comp (hidx.prod (const 1))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hrest := bitsDropWithInput (id' (encIn:=encBits)) hnext
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hguard := binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp hlen)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hsome := (optionSome (encPair encUnary encBits)).comp (hidx.prod hrest)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact hguard.ite_decide hsome (const none)

end APSCounting893.Main
end Component_49

section Component_50
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma apsCanonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w++[b])=b := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w with
    | nil => rfl
    | cons c w => exact ih

lemma apsCanonicalBits_reverse_getD (w : Word) : canonicalBits w=w.reverse.getD 0 true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [apsCanonicalBits_append_singleton]

lemma native_apsCanonicalBits : ComputableTidilyInPolyTime canonicalBits encBits encBool := by
  have hh:=bitsGetDWithInput bitsReverse (const 0) true
  apply hh.of_enc_eq
  intro w
  rw [apsCanonicalBits_reverse_getD]


def fastBinaryPayload (p : ℕ × Word) : Option (ℕ × Word):=
  if p.1≤p.2.length then
    if canonicalBits (p.2.take p.1) then some (ofBits (p.2.take p.1),p.2.drop p.1) else none
  else none

lemma native_fastBinaryPayload : ComputableTidilyInPolyTime fastBinaryPayload
    (encPair encUnary encBits) (encOption (encPair encNat encBits)) := by
  have hn:=fst encUnary encBits
  have hw:=snd encUnary encBits
  have hlength:=length_bits.comp hw
  have hguard:=binary_le' (unary_to_binary.comp hn) (unary_to_binary.comp hlength)
  have htake:=bitsTakeWithInput hw hn
  have hdrop:=bitsDropWithInput hw hn
  have hvalue:=bitsToNat.comp htake
  have hcanon:=native_apsCanonicalBits.comp htake
  have hsome:=(optionSome (encPair encNat encBits)).comp (hvalue.prod hdrop)
  have hinner:=hcanon.cond hsome (const none)
  exact hguard.ite_decide hinner (const none)

lemma fastBinaryPayload_eq (p : ℕ × Word) : fastBinaryPayload p=
    if p.1≤p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_50

section Component_51
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeNat : ComputableTidilyInPolyTime decodeNat encBits
    (encOption (encPair encNat encBits)) := by
  have hbody:=native_fastBinaryPayload.comp (snd encBits (encPair encUnary encBits))
  have hh:=optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>fastBinaryPayload p)
    native_fastUnaryPrefix (const (none : Option (ℕ × Word))) hbody
  apply hh.of_enc_eq
  intro w
  rw [fastUnaryPrefix_eq_readUnary]
  unfold decodeNat
  cases hp : readUnary w with
  | none => rfl
  | some p =>
    simp only [Option.elim_some,fastBinaryPayload_eq]
    rfl

end APSCounting893.Main
end Component_51

section Component_52
set_option autoImplicit false
set_option maxHeartbeats 4000000

section CodecPart_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma unaryPrefix_append_injective (a b : ℕ) (u v : Word)
    (h : List.replicate a true ++ false :: u = List.replicate b true ++ false :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hab, huv⟩ := ih b h
          exact ⟨congrArg Nat.succ hab, huv⟩

lemma nat_bits_fold (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp only [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

lemma encodeNat_append_injective (a b : ℕ) (u v : Word)
    (h : encodeNat a ++ u = encodeNat b ++ v) : a = b ∧ u = v := by
  have hh : List.replicate a.bits.length true ++ false :: (a.bits ++ u) =
      List.replicate b.bits.length true ++ false :: (b.bits ++ v) := by
    simpa only [encodeNat, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  obtain ⟨hlen, hsuffix⟩ := unaryPrefix_append_injective _ _ _ _ hh
  have hbits : a.bits = b.bits := by
    have ht := congrArg (List.take a.bits.length) hsuffix
    rw [List.take_left] at ht
    rwa [hlen, List.take_left] at ht
  have hab : a = b := by
    have ht := congrArg (List.foldr Nat.bit 0) hbits
    simpa only [nat_bits_fold] using ht
  subst b
  exact ⟨rfl, List.append_cancel_left hsuffix⟩

lemma encodeNatList_append_injective (l l' : List ℕ) (u v : Word)
    (h : encodeList encodeNat l ++ u = encodeList encodeNat l' ++ v) : l = l' ∧ u = v := by
  have hh : encodeNat l.length ++ (l.flatMap encodeNat ++ u) =
      encodeNat l'.length ++ (l'.flatMap encodeNat ++ v) := by simpa only [encodeList, List.append_assoc] using h
  obtain ⟨hlen, hsuffix⟩ := encodeNat_append_injective _ _ _ _ hh
  clear h hh
  induction l generalizing l' with
  | nil =>
      have hl' : l' = [] := List.length_eq_zero_iff.mp hlen.symm
      subst l'
      exact ⟨rfl, hsuffix⟩
  | cons a l ih =>
      cases l' with
      | nil => simp at hlen
      | cons b l' =>
          have hh : encodeNat a ++ (l.flatMap encodeNat ++ u) =
              encodeNat b ++ (l'.flatMap encodeNat ++ v) := by
            simpa only [List.flatMap_cons, List.append_assoc] using hsuffix
          obtain ⟨hab, hs⟩ := encodeNat_append_injective _ _ _ _ hh
          obtain ⟨hll, huv⟩ := ih l' (Nat.succ.inj hlen) hs
          exact ⟨congrArg₂ List.cons hab hll, huv⟩

lemma coefficientPart_append_injective (p p' : CoefficientPart) (u v : Word)
    (h : p.encode ++ u = p'.encode ++ v) : p = p' ∧ u = v := by
  cases p <;> cases p' <;> simp_all [CoefficientPart.encode]

lemma coefficientQuery_injective {k : ℕ}
    (x x' : Word) (e e' : Fin (k + 1) →₀ ℕ) (part part' : CoefficientPart) (q q' : ℕ)
    (h : coefficientQuery x e part q = coefficientQuery x' e' part' q') :
    x = x' ∧ e = e' ∧ part = part' ∧ q = q' := by
  have hh := encodeNat_append_injective x.length x'.length
    (x ++ encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q)
    (x' ++ encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q')
    (by simpa only [coefficientQuery, List.append_assoc] using h)
  have hx : x = x' := by
    have ht := congrArg (List.take x.length) hh.2
    simp only [List.append_assoc] at ht
    rw [List.take_left] at ht
    rwa [hh.1, List.take_left] at ht
  subst x'
  have hs := List.append_cancel_left (show
    x ++ (encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q) =
    x ++ (encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q') from
      by simpa only [List.append_assoc] using hh.2)
  obtain ⟨helist, hs⟩ := encodeNatList_append_injective _ _
    (part.encode ++ encodeNat q) (part'.encode ++ encodeNat q')
    (by simpa only [List.append_assoc] using hs)
  have he : e = e' := by
    apply Finsupp.ext
    intro i
    exact congrFun (List.ofFn_injective helist) i
  obtain ⟨hpart, hq⟩ := coefficientPart_append_injective _ _ _ _ hs
  have hq' : q = q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl, he, hpart, hq'⟩

lemma coefficientBitLanguage_query_iff {k : ℕ} (rho : CoefficientRepresentation k)
    (x : Word) (e : Fin (k + 1) →₀ ℕ) (part : CoefficientPart) (q : ℕ) :
    CoefficientBitLanguage rho (coefficientQuery x e part q) ↔ representationBit (rho x e) part q = true := by
  constructor
  · rintro ⟨x', e', part', q', h, hb⟩
    obtain ⟨hx, he, hp, hq⟩ := coefficientQuery_injective _ _ _ _ _ _ _ _ h
    subst x'; subst e'; subst part'; subst q'
    exact hb
  · intro h
    exact ⟨x, e, part, q, rfl, h⟩

end APSCounting893.Main
end CodecPart_0

section CodecPart_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

def incrementBits : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: incrementBits w

lemma incrementBits_length_le (w : Word) : (incrementBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incrementBits] <;> omega

lemma incrementBits_nat_bits (n : ℕ) : incrementBits n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      cases b with
      | false =>
          rw [Nat.bits_append_bit n false hn]
          have heq : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
          rw [heq, Nat.bits_append_bit n true (by intro; rfl)]
          rfl
      | true =>
          rw [Nat.bits_append_bit n true hn]
          change false :: incrementBits n.bits = _
          rw [ih]
          have heq : Nat.bit true n + 1 = Nat.bit false (n + 1) := by simp [Nat.bit_val]; omega
          rw [heq, Nat.bits_append_bit (n + 1) false (by intro h; omega)]

lemma incrementBits_ne_nil (w : Word) : incrementBits w ≠ [] := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [incrementBits]

lemma canonicalBits_tail (b : Bool) (w : Word) (h : canonicalBits (b :: w) = true) :
    canonicalBits w = true := by
  cases w <;> simpa [canonicalBits] using h

lemma bitsValue_pos_of_canonical {w : Word} (h : canonicalBits w = true) (hne : w ≠ []) :
    0 < bitsValue w := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons b w ih =>
      cases w with
      | nil =>
          have hb : b = true := h
          subst b
          decide
      | cons c w =>
          have ht : 0 < bitsValue (c :: w) := ih (canonicalBits_tail b _ h) (by simp)
          cases b <;> simp only [bitsValue, List.foldr_cons, Nat.bit_val] at ht ⊢ <;> omega

lemma bitsValue_bits_of_canonical (w : Word) (h : canonicalBits w = true) :
    (bitsValue w).bits = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      have hw := canonicalBits_tail b w h
      change (Nat.bit b (bitsValue w)).bits = b :: w
      rw [Nat.bits_append_bit (bitsValue w) b]
      · rw [ih hw]
      · intro hn
        by_cases hz : w = []
        · subst w
          exact h
        · exact ((bitsValue_pos_of_canonical hw hz).ne' hn).elim

lemma canonicalBits_nat_bits (n : ℕ) : canonicalBits n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      by_cases hz : n = 0
      · subst n
        exact hn rfl
      · have hnil : n.bits ≠ [] := by
          intro heq
          have hv := nat_bits_fold n
          rw [heq] at hv
          exact hz hv.symm
        cases hw : n.bits with
        | nil => exact (hnil hw).elim
        | cons c w => simpa [canonicalBits, hw] using ih

lemma canonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w ++ [b]) = b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons c w => exact ih

lemma canonicalBits_eq_reverse_headD (w : Word) : canonicalBits w = w.reverse.headD true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [canonicalBits_append_singleton]

lemma nat_bits_reverse_head (n : ℕ) : n.bits.reverse.headD true = true := by
  rw [← canonicalBits_eq_reverse_headD, canonicalBits_nat_bits]

end APSCounting893.Main
end CodecPart_1

section CodecPart_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

lemma readUnary_code (k : ℕ) (rest : Word) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, readUnary, ih, Option.map_some]

lemma readUnary_inverse (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w = List.replicate k true ++ false :: rest := by
  induction w generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b w ih =>
      cases b with
      | false =>
          have heq : (0, w) = (k, rest) := by simpa [readUnary] using h
          cases heq
          rfl
      | true =>
          cases hw : readUnary w with
          | none => simp [readUnary, hw] at h
          | some p =>
              have heq : (p.1 + 1, p.2) = (k, rest) := by simpa [readUnary, hw] using h
              obtain ⟨hk, hr⟩ := Prod.mk.inj heq
              subst k
              rw [← hr, ih p.1 p.2 hw]
              simp [List.replicate_succ]

lemma decodeNat_code (n : ℕ) (rest : Word) : decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  have hw : encodeNat n ++ rest = List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp [encodeNat, List.append_assoc]
  rw [hw]
  simp [decodeNat, readUnary_code, List.take_left, canonicalBits_nat_bits, bitsValue, nat_bits_fold]

lemma decodeNat_inverse (w : Word) (n : ℕ) (rest : Word) (h : decodeNat w = some (n, rest)) :
    w = encodeNat n ++ rest := by
  cases hu : readUnary w with
  | none => simp [decodeNat, hu] at h
  | some p =>
      have hw := readUnary_inverse w p.1 p.2 hu
      by_cases hlen : p.1 ≤ p.2.length
      · by_cases hc : canonicalBits (p.2.take p.1) = true
        · have heq : (bitsValue (p.2.take p.1), p.2.drop p.1) = (n, rest) := by
            simpa [decodeNat, hu, hlen, hc] using h
          obtain ⟨hn, hr⟩ := Prod.mk.inj heq
          have hb : n.bits = p.2.take p.1 := by rw [← hn]; exact bitsValue_bits_of_canonical _ hc
          have hk : n.bits.length = p.1 := by rw [hb, List.length_take, Nat.min_eq_left hlen]
          rw [hw]
          simp only [encodeNat, hk]
          rw [hb, ← hr]
          simp [List.append_assoc]
        · simp [decodeNat, hu, hlen, hc] at h
      · simp [decodeNat, hu, hlen] at h

lemma readUnary_none_iff (w : Word) : readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
      cases b with
      | false => simp [readUnary, List.replicate_succ]
      | true => simpa [readUnary, List.replicate_succ] using ih

lemma readUnary_length (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w.length = k + 1 + rest.length := by
  rw [readUnary_inverse w k rest h]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end APSCounting893.Main
end CodecPart_2
end Component_52

section Component_53
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeSignedNat : ComputableTidilyInPolyTime decodeSignedNat encBits
    (encOption (encPair (encPair encBool encNat) encBits)) := by
  have htail:=bitsDropWithInput (id' (encIn:=encBits)) (const 1)
  have hvalue:=native_decodeNat.comp htail
  have hword:=fst encBits (encPair encNat encBits)
  have hparsed:=snd encBits (encPair encNat encBits)
  have hsign:=bitsGetDWithInput hword (const 0) false
  have hnumber:=(fst encNat encBits).comp hparsed
  have hrest:=(snd encNat encBits).comp hparsed
  have hbody:=(optionSome (encPair (encPair encBool encNat) encBits)).comp ((hsign.prod hnumber).prod hrest)
  have hh:=optionElimWithInput (body:=fun (w : Word) (p : ℕ × Word)=>some ((w.getD 0 false,p.1),p.2))
    hvalue (const (none : Option ((Bool × ℕ) × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decodeSignedNat
  dsimp only [Function.comp_apply]
  cases decodeNat (w.drop 1) <;> rfl

lemma decodeSignedNat_encodeInt (z : ℤ) (rest : Word) :
    decodeSignedNat (encodeInt z++rest)=some ((decide (z<0),z.natAbs),rest) := by
  simp [decodeSignedNat,encodeInt,decodeNat_code]

end APSCounting893.Main
end Component_53

section Component_54
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderBind {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : α → Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime (fun p : α × Word=>db p.1 p.2)
      (encPair encA encBits) (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderBind da db) encBits (encOption (encPair encB encBits)) := by
  have hbody:=hb.comp (snd encBits (encPair encA encBits))
  exact optionElimWithInput (body:=fun (_ : Word) (p : α × Word)=>db p.1 p.2)
    ha (const (none : Option (β × Word))) hbody


lemma native_decoderPair {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime db encBits (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderPair da db) encBits (encOption (encPair (encPair encA encB) encBits)) := by
  have hvalue:=hb.comp (snd encA encBits)
  have hsaved:=fst (encPair encA encBits) (encPair encB encBits)
  have hparsed:=snd (encPair encA encBits) (encPair encB encBits)
  have hleft:=(fst encA encBits).comp hsaved
  have hright:=(fst encB encBits).comp hparsed
  have hrest:=(snd encB encBits).comp hparsed
  have hsome:=(optionSome (encPair (encPair encA encB) encBits)).comp ((hleft.prod hright).prod hrest)
  have hinner:=optionElimWithInput
    (body:=fun (saved : α × Word) (p : β × Word)=>some ((saved.1,p.1),p.2))
    hvalue (const (none : Option ((α × β) × Word))) hsome
  exact native_decoderBind encA (encPair encA encB) da _ ha hinner

lemma decoderPair_success {α β : Type} (da : Word → Option (α × Word))
    (db : Word → Option (β × Word)) (w rest rest' : Word) (a : α) (b : β)
    (ha : da w=some (a,rest)) (hb : db rest=some (b,rest')) :
    decoderPair da db w=some ((a,b),rest') := by
  simp [decoderPair,decoderBind,ha,hb]

end APSCounting893.Main
end Component_54

section Component_55
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeRawRational : ComputableTidilyInPolyTime decodeRawRational encBits
    (encOption (encPair (encPair (encPair encBool encNat) encNat) encBits)) :=
  native_decoderPair (encPair encBool encNat) encNat decodeSignedNat decodeNat native_decodeSignedNat native_decodeNat

lemma decodeRawRational_encodeRat (q : ℚ) (rest : Word) :
    decodeRawRational (encodeRat q++rest)=some (((decide (q.num<0),q.num.natAbs),q.den),rest) := by
  apply decoderPair_success decodeSignedNat decodeNat _ (encodeNat q.den++rest) rest _ _
  · simpa [encodeRat,List.append_assoc] using decodeSignedNat_encodeInt q.num (encodeNat q.den++rest)
  · exact decodeNat_code q.den rest

end APSCounting893.Main
end Component_55

section Component_56
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderManyStep {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime
      (fun p : (ℕ × Word) × ManyState α => decoderManyStep da p.1 p.2)
      (encPair (encPair encNat encBits) (encOption (encPair (encList encA) encBits)))
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := (fst (encPair encI (encOption encS)) encS).fst'
  have hs := snd (encPair encI (encOption encS)) encS
  have hacc := hs.fst'
  have hcursor := hs.snd'
  have hcount := hi.fst'
  have hlimit := length_bits.comp hi.snd'
  have hparse := ha.comp (bitsTakeWithInput hcursor hlimit)
  have hsaved := fst (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hparsed := snd (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hnewacc := cons' hparsed.fst' (hacc.comp hsaved)
  have hnew := (optionSome encS).comp (hnewacc.prod hparsed.snd')
  have hbody := optionElimWithInput
    (body := fun (saved : ((ℕ × Word) × ManyState α) × (List α × Word))
      (p : α × Word) => some (p.1 :: saved.2.1,p.2))
    hparse (const (none : ManyState α)) hnew
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hacc)) hcount
  have hkeep := (optionSome encS).comp hs
  have hinner := hguard.ite_decide hkeep hbody
  exact optionElimWithInput
    (body := fun (p : (ℕ × Word) × ManyState α) (s : List α × Word) =>
      if s.1.length = p.1.1 then some s
      else (da (s.2.take p.1.2.length)).elim none fun q => some (q.1 :: s.1,q.2))
    (snd encI (encOption encS)) (const (none : ManyState α)) hinner

end APSCounting893.Main
end Component_56

section Component_57
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma decoderManyStep_growth {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word)) (c d : ℕ)
    (hsize : ∀ w, (encOption (encPair encA encBits) (da w)).length ≤ c*(w.length+1)^d)
    (input : ℕ × Word) (state : ManyState α) :
    (encOption (encPair (encList encA) encBits) (decoderManyStep da input state)).length ≤
      (encOption (encPair (encList encA) encBits) state).length +
        2*c*(input.2.length+1)^d := by
  cases state with
  | none => simp [decoderManyStep]
  | some s =>
    unfold decoderManyStep
    simp only [Option.elim_some]
    split
    · omega
    · have h := hsize (s.2.take input.2.length)
      have hlen : (s.2.take input.2.length).length+1 ≤ input.2.length+1 := by
        simp only [List.length_take]; omega
      have hp : c*((s.2.take input.2.length).length+1)^d ≤ c*(input.2.length+1)^d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
      cases hd : da (s.2.take input.2.length) with
      | none => simp
      | some p =>
        rw [hd] at h
        simp only [Option.elim_some,encOption_some,List.length_cons,length_encPair,
          encList_cons,List.length_append,length_frame,encBits_apply] at h ⊢
        simp only [Nat.mul_assoc] at *
        omega

lemma native_decoderManyLoop {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderManyLoop da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  obtain ⟨c,d,hsize⟩ := ha.polyBounded_length.exists_le
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hcount := length_bits.comp (snd encNat encBits)
  have hinit := (optionSome encS).comp ((const ([] : List α)).prod (snd encNat encBits))
  apply iterateWithInput_of_bounded_growth hcount hinit (native_decoderManyStep encA da ha)
  refine ⟨PolyBounded.of_forall_le (2*c) d ?_,decoderManyStep_growth encA da c d ?_⟩
  · intro input
    have hlen := length_le_encPair_right encNat encBits input
    simp only [encBits_apply] at hlen
    exact Nat.mul_le_mul_left (2*c) (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
  · simpa only [encBits_apply] using hsize

end APSCounting893.Main
end Component_57

section Component_58
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderMany {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderMany da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := fst encI encS
  have hs := snd encI encS
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hs.fst')) hi.fst'
  have hreverse := (listReverse encA).comp hs.fst'
  have hsome := (optionSome encS).comp (hreverse.prod hs.snd')
  have hbody := hguard.ite_decide hsome (const (none : ManyState α))
  exact optionElimWithInput
    (body := fun (p : ℕ × Word) (s : List α × Word) =>
      if s.1.length = p.1 then some (s.1.reverse,s.2) else none)
    (native_decoderManyLoop encA da ha) (const (none : ManyState α)) hbody

lemma native_decoderMap {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (f : α → β) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hf : ComputableTidilyInPolyTime f encA encB) :
    ComputableTidilyInPolyTime (decoderMap f da) encBits (encOption (encPair encB encBits)) := by
  have hp := snd encBits (encPair encA encBits)
  have hbody := (optionSome (encPair encB encBits)).comp ((hf.comp hp.fst').prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (_ : Word) (p : α × Word) => some (f p.1,p.2))
    ha (const (none : Option (β × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decoderMap
  cases da w <;> rfl

end APSCounting893.Main
end Component_58

section Component_59
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderWith {α β γ : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (encC : γ ↪ Word) (da : Word → Option (β × Word)) (f : α → β → γ)
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encB encBits)))
    (hf : ComputableTidilyInPolyTime (fun p : α × β => f p.1 p.2) (encPair encA encB) encC) :
    ComputableTidilyInPolyTime (decoderWith da f) (encPair encA encBits)
      (encOption (encPair encC encBits)) := by
  have hparse := ha.comp (snd encA encBits)
  have hs := fst (encPair encA encBits) (encPair encB encBits)
  have hp := snd (encPair encA encBits) (encPair encB encBits)
  have hv := hf.comp (hs.fst'.prod hp.fst')
  have hsome := (optionSome (encPair encC encBits)).comp (hv.prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (saved : α × Word) (q : β × Word) => some (f saved.1 q.1,q.2))
    hparse (const (none : Option (γ × Word))) hsome
  apply hh.of_enc_eq
  intro p
  unfold decoderWith
  dsimp only [Function.comp_apply]
  cases da p.2 <;> rfl

lemma native_decoderList {α : Type} (encA : α ↪ Word) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderList da) encBits
      (encOption (encPair (encList encA) encBits)) :=
  native_decoderBind encNat (encList encA) decodeNat _ native_decodeNat (native_decoderMany encA da ha)

end APSCounting893.Main
end Component_59

section Component_60
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

end APSCounting893.Main
end Component_60

section Component_61
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_rawVariable : ComputableTidilyInPolyTime rawVariable encNat encRawGate := by
  exact (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const false)))

lemma native_rawConstant : ComputableTidilyInPolyTime rawConstant
    (encPair (encPair encBool encNat) encNat) encRawGate := by
  have hi := id' (encIn:=encPair (encPair encBool encNat) encNat)
  exact (const 1).prod (hi.fst'.snd'.prod (hi.snd'.prod hi.fst'.fst'))

lemma native_rawOperation : ComputableTidilyInPolyTime
    (fun p : ℕ × (ℕ × ℕ) => rawOperation p.1 p.2)
    (encPair encNat (encPair encNat encNat)) encRawGate := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const false)))

lemma native_decodeRawConstantBody : ComputableTidilyInPolyTime decodeRawConstantBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hz := (optionSome (encPair encRawGate encBits)).comp
    ((const (rawConstant ((false,0),1))).prod hw)
  have hr := (native_decoderMap _ _ rawConstant decodeRawRational
    native_decodeRawRational native_rawConstant).comp hw
  exact hzero.ite_decide hz (hone.ite_decide hr (const none))

lemma native_decodeRawConstant : ComputableTidilyInPolyTime decodeRawConstant encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawConstantBody

lemma native_decodeRawGateBody : ComputableTidilyInPolyTime decodeRawGateBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hsmall := binary_le' hn (const 5)
  have hv := (native_decoderMap encNat encRawGate rawVariable decodeNat
    native_decodeNat native_rawVariable).comp hw
  have hc := native_decodeRawConstant.comp hw
  have hop := native_decoderWith encNat (encPair encNat encNat) encRawGate
    (decoderPair decodeNat decodeNat) rawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_rawOperation
  exact hzero.ite_decide hv (hone.ite_decide hc (hsmall.ite_decide hop (const none)))

lemma native_decodeRawGate : ComputableTidilyInPolyTime decodeRawGate encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawGateBody

lemma native_decodeRawCircuit : ComputableTidilyInPolyTime decodeRawCircuit encBits
    (encOption (encPair encRawCircuit encBits)) :=
  native_decoderPair encNat (encPair (encList encRawGate) (encList encNat)) decodeNat _
    native_decodeNat
    (native_decoderPair (encList encRawGate) (encList encNat) _ _
      (native_decoderList encRawGate decodeRawGate native_decodeRawGate)
      (native_decoderList encNat decodeNat native_decodeNat))

end APSCounting893.Main
end Component_61

section Component_62
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decoderManyStep_idle {α : Type} (da : Word → Option (α × Word)) (input : ℕ × Word)
    (acc : List α) (rest : Word) (h : acc.length = input.1) :
    decoderManyStep da input (some (acc,rest)) = some (acc,rest) := by
  simp [decoderManyStep,h]

lemma decoderManyStep_steps {α : Type} (da : Word → Option (α × Word))
    (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length)
    (xs acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]

lemma decoderMany_code {α : Type} (da : Word → Option (α × Word)) (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length) (xs : List α) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs,rest) := by
  let w := xs.flatMap encode ++ rest
  have hxlen : xs.length ≤ w.length := by
    have hh : ∀ ys : List α, ys.length ≤ (ys.flatMap encode).length := by
      intro ys
      induction ys with
      | nil => simp
      | cons a ys ih =>
        have := hpos a
        simp only [List.length_cons,List.flatMap_cons,List.length_append]
        omega
    have := hh xs
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_steps da encode hparse hpos xs [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) xs.reverse rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop]

end APSCounting893.Main
end Component_62

section Component_63
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decodeRawConstant_empty (rest : Word) :
    decodeRawConstant (encodeList encodeRat [] ++ rest) =
      some (rawConstant ((false,0),1),rest) := by
  simp [decodeRawConstant,decoderBind,encodeList,decodeNat_code,decodeRawConstantBody]

lemma decodeRawConstant_singleton (q : ℚ) (rest : Word) :
    decodeRawConstant (encodeList encodeRat [q] ++ rest) =
      some (rawConstant ((decide (q.num<0),q.num.natAbs),q.den),rest) := by
  simp [decodeRawConstant,decoderBind,encodeList,List.append_assoc,decodeNat_code,
    decodeRawConstantBody,decoderMap,decodeRawRational_encodeRat]

lemma decodeRawGate_code {n : ℕ} (g : ArithmeticGate n)
    (hvalid : match g with | .constant cs => cs.length ≤ 1 | _ => True)
    (rest : Word) :
    decodeRawGate (g.encode ++ rest) = some (g.raw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeRawGateBody,decoderMap]
  | constant cs =>
    have hc : cs=[] ∨ ∃ q, cs=[q] := by
      cases cs with
      | nil => exact Or.inl rfl
      | cons q cs =>
        cases cs with
        | nil => exact Or.inr ⟨q,rfl⟩
        | cons q' cs => simp at hvalid
    rcases hc with rfl | ⟨q,rfl⟩
    · simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
        List.append_assoc,decodeNat_code,decodeRawGateBody,decodeRawConstant_empty]
    · simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
        List.append_assoc,decodeNat_code,decodeRawGateBody,decodeRawConstant_singleton]
  | add a b | sub a b | mul a b | div a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeRawGateBody,decoderWith,decoderPair]

lemma arithmeticGate_encode_pos {n : ℕ} (g : ArithmeticGate n) : 0 < g.encode.length := by
  have h (k : ℕ) : 0 < (encodeNat k).length := by
    simp [encodeNat]
  cases g <;> simp only [ArithmeticGate.encode,List.length_append] <;> have := h 0 <;>
    simp only [encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil] <;> omega

end APSCounting893.Main
end Component_63

section Component_64
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace APSCounting893.Main

lemma decoderManyStep_mapped_steps {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α)
    (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse.map value ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (value a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse a (by simp)]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(value a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (fun b hb => hparse b (by simp [hb])) (fun b hb => hpos b (by simp [hb])) (value a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]


lemma decoderMany_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs.map value,rest) := by
  let w := xs.flatMap encode ++ rest
  have hh : ∀ (ys : List β), (∀ a ∈ ys, 0 < (encode a).length) →
      ys.length ≤ (ys.flatMap encode).length := by
    intro ys hy
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have hi := ih (fun b hb => hy b (by simp [hb]))
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have hxlen : xs.length ≤ w.length := by
    have := hh xs hpos
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_mapped_steps da encode value xs hparse hpos [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) (xs.reverse.map value) rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse.map value,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop,List.map_reverse]

lemma decoderList_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderList da (encodeList encode xs ++ rest) = some (xs.map value,rest) := by
  simp only [decoderList,decoderBind,encodeList,List.append_assoc,decodeNat_code,Option.elim_some]
  exact decoderMany_mapped_code da encode value xs hparse hpos rest

end APSCounting893.Main
end Component_64

section Component_65
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace APSCounting893.Main

lemma decodeRawCircuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit .rational C) (rest : Word) :
    decodeRawCircuit (C.encode ++ rest) = some (C.raw,rest) := by
  have hgate : ∀ g ∈ C.gates, ∀ rest, decodeRawGate (g.encode++rest)=some (g.raw,rest) := by
    intro g hg rest
    apply decodeRawGate_code
    have hh := hvalid.1 g hg
    cases g with
    | constant cs => exact hh.1
    | «variable» i | add a b | sub a b | mul a b | div a b => trivial
  have hgs : ∀ rest, decoderList decodeRawGate (encodeList ArithmeticGate.encode C.gates++rest)=
      some (C.gates.map ArithmeticGate.raw,rest) := by
    intro rest
    exact decoderList_mapped_code decodeRawGate ArithmeticGate.encode ArithmeticGate.raw C.gates
      hgate (fun g _ => arithmeticGate_encode_pos g) rest
  have hos : ∀ rest, decoderList decodeNat (encodeList encodeNat C.outputs++rest)=
      some (C.outputs,rest) := by
    intro rest
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ rest => decodeNat_code a rest)
      (fun a _ => by simp [encodeNat]) rest
  unfold decodeRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.raw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates ++ encodeList encodeNat C.outputs ++ rest) rest n (C.gates.map ArithmeticGate.raw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.raw) C.outputs
    · simpa [List.append_assoc] using hgs (encodeList encodeNat C.outputs++rest)
    · exact hos rest

end APSCounting893.Main
end Component_65

section Component_66
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

lemma native_encodeList {α : Type} (encA : α ↪ Word) (f : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) :
    ComputableTidilyInPolyTime (encodeList f) (encList encA) encBits := by
  have hcount := native_encodeNat.comp (unary_to_binary.comp (length_list encA))
  have hwords := map hf
  have hflat := bitsFlatten hwords
  have hh := bitsAppend hcount hflat
  apply hh.of_enc_eq
  intro xs
  simp only [encodeList,Function.comp_def,List.flatMap_def]

def encodeRawSigned (z : Bool × ℕ) : Word := z.1::encodeNat z.2

lemma native_encodeRawSigned : ComputableTidilyInPolyTime encodeRawSigned
    (encPair encBool encNat) encBits := by
  have hi := id' (encIn:=encPair encBool encNat)
  exact bitsCons hi.fst' (native_encodeNat.comp hi.snd')

def encodeRawAssignment (a : RawAssignment) : Word :=
  encodeList (fun e => encodeNat e.1++encodeRawSigned e.2) a

lemma native_encodeRawAssignment : ComputableTidilyInPolyTime encodeRawAssignment
    encRawAssignment encBits := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  exact native_encodeList _ _ (bitsAppend (native_encodeNat.comp hi.fst')
    (native_encodeRawSigned.comp hi.snd'))

lemma decodeSignedNat_raw_code (z : Bool × ℕ) (rest : Word) :
    decodeSignedNat (encodeRawSigned z++rest)=some (z,rest) := by
  rcases z with ⟨b,a⟩
  simp [decodeSignedNat,encodeRawSigned,decodeNat_code]

end APSCounting893.Main
end Component_66

section Component_67
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawSignedInteger (r : Bool × ℕ) : ℤ:=if r.1 then -(r.2 : ℤ) else (r.2 : ℤ)
def rawSignedCanonical (r : Bool × ℕ) : Prop:=r.1=true → r.2≠0
def rawRationalCanonical (r : RawRational) : Prop:=
  0<r.2 ∧ Nat.Coprime r.1.2 r.2 ∧ rawSignedCanonical r.1
lemma raw_signed_integer_natAbs (r : Bool × ℕ) : (rawSignedInteger r).natAbs=r.2:=by
  rcases r with ⟨b,a⟩
  cases b <;> simp [rawSignedInteger]
lemma raw_signed_integer_sign (r : Bool × ℕ) (h : rawSignedCanonical r) :
    decide (rawSignedInteger r<0)=r.1 := by
  rcases r with ⟨b,a⟩
  cases b
  · simp [rawSignedInteger]
  · have ha : a≠0:=h rfl
    change decide (-(a : ℤ)<0)=true
    exact decide_eq_true (neg_neg_of_pos (by exact_mod_cast Nat.pos_of_ne_zero ha))
lemma raw_signed_integer_encode (r : Bool × ℕ) (h : rawSignedCanonical r) :
    encodeInt (rawSignedInteger r)=encodeRawSigned r := by
  simp only [encodeInt,encodeRawSigned,raw_signed_integer_natAbs,raw_signed_integer_sign r h]
lemma raw_signed_data_canonical (z : ℤ) : rawSignedCanonical (decide (z<0),z.natAbs) := by
  intro hz
  have hNeg : z<0:=of_decide_eq_true hz
  exact Int.natAbs_ne_zero.mpr hNeg.ne
lemma raw_rational_data_canonical (q : ℚ) :
    rawRationalCanonical ((decide (q.num<0),q.num.natAbs),q.den):=
  ⟨q.den_pos,q.reduced,raw_signed_data_canonical q.num⟩
def canonicalRawRationalValue (r : RawRational) (h : rawRationalCanonical r) : ℚ:=
  Rat.mk' (rawSignedInteger r.1) r.2 h.1.ne' (by rw [raw_signed_integer_natAbs];exact h.2.1)
lemma canonical_raw_rational_value_code (r : RawRational) (h : rawRationalCanonical r) :
    encodeRat (canonicalRawRationalValue r h)=encodeRawSigned r.1++encodeNat r.2 := by
  change encodeInt (rawSignedInteger r.1)++encodeNat r.2=_
  rw [raw_signed_integer_encode r.1 h.2.2]
end APSCounting893.Main
end Component_67

section Component_68
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev FullRawGate:=ℕ × (ℕ × (ℕ × List RawRational))
def encFullRawRational : RawRational ↪ Word:=encPair (encPair encBool encNat) encNat
def encFullRawGate : FullRawGate ↪ Word:=
  encPair encNat (encPair encNat (encPair encNat (encList encFullRawRational)))
def fullRawVariable (i : ℕ) : FullRawGate:=(0,(i,(0,[])))
def fullRawConstant (cs : List RawRational) : FullRawGate:=(1,(0,(0,cs)))
def fullRawOperation (tag : ℕ) (ab : ℕ × ℕ) : FullRawGate:=(tag,(ab.1,(ab.2,[])))
def fullRawRationalWord (r : RawRational) : Word:=encodeRawSigned r.1++encodeNat r.2
def fullRawGateWord (g : FullRawGate) : Word:=
  encodeNat g.1++if g.1=0 then encodeNat g.2.1 else
    if g.1=1 then encodeList fullRawRationalWord g.2.2.2 else encodeNat g.2.1++encodeNat g.2.2.1
abbrev FullRawCircuit:=ℕ × (List FullRawGate × List ℕ)
def encFullRawCircuit : FullRawCircuit ↪ Word:=
  encPair encNat (encPair (encList encFullRawGate) (encList encNat))
def fullRawCircuitWord (C : FullRawCircuit) : Word:=
  encodeNat C.1++encodeList fullRawGateWord C.2.1++encodeList encodeNat C.2.2
abbrev FullRawSample:=FullRawCircuit × List (Bool × ℕ)
def encFullRawSample : FullRawSample ↪ Word:=encPair encFullRawCircuit (encList (encPair encBool encNat))
def fullRawSampleWord (s : FullRawSample) : Word:=
  fullRawCircuitWord s.1++encodeList encodeRawSigned s.2

def decodeFullRawGateBody (p : ℕ × Word) : Option (FullRawGate × Word):=
  if p.1=0 then decoderMap fullRawVariable decodeNat p.2 else
    if p.1=1 then decoderMap fullRawConstant (decoderList decodeRawRational) p.2 else
      if p.1≤4 then decoderWith (decoderPair decodeNat decodeNat) fullRawOperation p else none
def decodeFullRawGate : Word → Option (FullRawGate × Word):=
  decoderBind decodeNat (fun tag w=>decodeFullRawGateBody (tag,w))
def decodeFullRawCircuit : Word → Option (FullRawCircuit × Word):=
  decoderPair decodeNat (decoderPair (decoderList decodeFullRawGate) (decoderList decodeNat))
def decodeFullRawSample : Word → Option (FullRawSample × Word):=
  decoderPair decodeFullRawCircuit (decoderList decodeSignedNat)
def fullRawSampleData (w : Word) : FullRawSample:=
  ((decodeFullRawSample w).getD (((0,([],[])),[]),[])).1
end APSCounting893.Main
end Component_68

section Component_69
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_full_raw_rational_word :
    ComputableTidilyInPolyTime fullRawRationalWord encFullRawRational encBits:=by
  have hi:=id' (encIn:=encFullRawRational)
  exact bitsAppend (native_encodeRawSigned.comp hi.fst') (native_encodeNat.comp hi.snd')
lemma native_full_raw_gate_word :
    ComputableTidilyInPolyTime fullRawGateWord encFullRawGate encBits:=by
  have hi:=id' (encIn:=encFullRawGate)
  have hTag:=hi.fst'
  have hA:=native_encodeNat.comp hi.snd'.fst'
  have hB:=native_encodeNat.comp hi.snd'.snd'.fst'
  have hCS:=(native_encodeList encFullRawRational fullRawRationalWord native_full_raw_rational_word).comp hi.snd'.snd'.snd'
  exact bitsAppend (native_encodeNat.comp hTag)
    (ite_decide (decide_eq' hTag (const 0)) hA
      (ite_decide (decide_eq' hTag (const 1)) hCS (bitsAppend hA hB)))
lemma native_full_raw_circuit_word :
    ComputableTidilyInPolyTime fullRawCircuitWord encFullRawCircuit encBits:=by
  have hi:=id' (encIn:=encFullRawCircuit)
  exact bitsAppend (bitsAppend (native_encodeNat.comp hi.fst')
    ((native_encodeList encFullRawGate fullRawGateWord native_full_raw_gate_word).comp hi.snd'.fst'))
    ((native_encodeList encNat encodeNat native_encodeNat).comp hi.snd'.snd')
lemma native_full_raw_sample_word :
    ComputableTidilyInPolyTime fullRawSampleWord encFullRawSample encBits:=by
  have hi:=id' (encIn:=encFullRawSample)
  exact bitsAppend (native_full_raw_circuit_word.comp hi.fst')
    ((native_encodeList (encPair encBool encNat) encodeRawSigned native_encodeRawSigned).comp hi.snd')
lemma native_full_raw_variable :
    ComputableTidilyInPolyTime fullRawVariable encNat encFullRawGate:=
  (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const ([] : List RawRational))))
lemma native_full_raw_constant :
    ComputableTidilyInPolyTime fullRawConstant (encList encFullRawRational) encFullRawGate:=
  (const 1).prod ((const 0).prod ((const 0).prod (id' (encIn:=encList encFullRawRational))))
lemma native_full_raw_operation :
    ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ)=>fullRawOperation p.1 p.2)
      (encPair encNat (encPair encNat encNat)) encFullRawGate:=by
  have hi:=id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const ([] : List RawRational))))
lemma native_decode_full_raw_gate_body :
    ComputableTidilyInPolyTime decodeFullRawGateBody (encPair encNat encBits)
      (encOption (encPair encFullRawGate encBits)):=by
  have hTag:=fst encNat encBits
  have hw:=snd encNat encBits
  have hVariable:=(native_decoderMap encNat encFullRawGate fullRawVariable decodeNat
    native_decodeNat native_full_raw_variable).comp hw
  have hConstant:=(native_decoderMap (encList encFullRawRational) encFullRawGate fullRawConstant
    (decoderList decodeRawRational)
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    native_full_raw_constant).comp hw
  have hOperation:=native_decoderWith encNat (encPair encNat encNat) encFullRawGate
    (decoderPair decodeNat decodeNat) fullRawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_full_raw_operation
  exact ite_decide (decide_eq' hTag (const 0)) hVariable
    (ite_decide (decide_eq' hTag (const 1)) hConstant
      (ite_decide (binary_le' hTag (const 4)) hOperation (const none)))
lemma native_decode_full_raw_gate :
    ComputableTidilyInPolyTime decodeFullRawGate encBits (encOption (encPair encFullRawGate encBits)):=
  native_decoderBind encNat encFullRawGate decodeNat _ native_decodeNat native_decode_full_raw_gate_body
lemma native_decode_full_raw_circuit :
    ComputableTidilyInPolyTime decodeFullRawCircuit encBits (encOption (encPair encFullRawCircuit encBits)):=
  native_decoderPair encNat _ decodeNat _ native_decodeNat
    (native_decoderPair (encList encFullRawGate) (encList encNat) _ _
      (native_decoderList encFullRawGate decodeFullRawGate native_decode_full_raw_gate)
      (native_decoderList encNat decodeNat native_decodeNat))
lemma native_decode_full_raw_sample :
    ComputableTidilyInPolyTime decodeFullRawSample encBits (encOption (encPair encFullRawSample encBits)):=
  native_decoderPair encFullRawCircuit (encList (encPair encBool encNat)) _ _ native_decode_full_raw_circuit
    (native_decoderList (encPair encBool encNat) decodeSignedNat native_decodeSignedNat)
lemma native_full_raw_sample_data : ComputableTidilyInPolyTime fullRawSampleData encBits encFullRawSample:=
  (optionGetDWithInput native_decode_full_raw_sample (const (((0,([],[])),[]),[]))).fst'
end APSCounting893.Main
end Component_69

section Component_70
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientPresentationRest (w : Word) : Word :=
  if w.headD false then
    let characteristic := (decodeNat (w.drop 1)).getD (0,[])
    ((decoderList decodeNat characteristic.2).getD ([],[])).2
  else if (w.drop 1).headD false then
    ((decoderList decodeRawRational (w.drop 2)).getD ([],[])).2
  else w.drop 2
lemma native_coefficient_presentation_rest :
    ComputableTidilyInPolyTime coefficientPresentationRest encBits encBits := by
  have hi := id' (encIn:=encBits)
  have hDrop1 := bitsDropWithInput hi (const (1 : ℕ))
  have hDrop2 := bitsDropWithInput hi (const (2 : ℕ))
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  have hCharacteristic := optionGetDWithInput (native_decodeNat.comp hDrop1) (const (0,[]))
  have hNatList := native_decoderList encNat decodeNat native_decodeNat
  have hFinite := (optionGetDWithInput (hNatList.comp hCharacteristic.snd') (const ([],[]))).snd'
  have hRatList := native_decoderList encFullRawRational decodeRawRational native_decodeRawRational
  have hNumber := (optionGetDWithInput (hRatList.comp hDrop2) (const ([],[]))).snd'
  have h := hHead.cond hFinite ((hHead.comp hDrop1).cond hNumber hDrop2)
  exact h
end APSCounting893.Main
end Component_70

section Component_71
set_option autoImplicit false
namespace APSCounting893.Main
def circuitGateReferencesBelow {n : ℕ} (bound : ℕ) : ArithmeticGate n → Prop
  | .add a b | .sub a b | .mul a b | .div a b=>a < bound ∧ b < bound
  | _=>True
def circuitGateNoDivision {n : ℕ} : ArithmeticGate n → Prop
  | .div _ _=>False
  | _=>True
lemma division_free_gate_polynomial_value {n : ℕ} (P : CoefficientPresentation)
    (prior : List (CircuitFunctionField P n)) (g : ArithmeticGate n)
    (hBound : circuitGateReferencesBelow prior.length g) (hNoDiv : circuitGateNoDivision g)
    (hPrior : ∀ v∈prior,∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v) :
    ∃ v,gateValue P prior g=some v ∧ ∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v := by
  classical
  cases g with
  | «variable» i => exact ⟨_,rfl,MvPolynomial.X i,rfl⟩
  | constant cs => exact ⟨_,rfl,MvPolynomial.C (P.scalar cs),rfl⟩
  | add a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]+prior[b],?_,pa+pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_add,hpa,hpb]
  | sub a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]-prior[b],?_,pa-pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_sub,hpa,hpb]
  | mul a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]*prior[b],?_,pa*pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_mul,hpa,hpb]
  | div a b => cases hNoDiv
end APSCounting893.Main
end Component_71

section Component_72
set_option autoImplicit false
namespace APSCounting893.Main
def rationalEncodingData (q : ℚ) : RawRational:=((decide (q.num < 0),q.num.natAbs),q.den)
def ArithmeticGate.fullRaw {n : ℕ} : ArithmeticGate n → FullRawGate
  | .variable i=>fullRawVariable i.val
  | .constant cs=>fullRawConstant (cs.map rationalEncodingData)
  | .add a b=>fullRawOperation 2 (a,b)
  | .sub a b=>fullRawOperation 3 (a,b)
  | .mul a b=>fullRawOperation 4 (a,b)
  | .div a b=>fullRawOperation 5 (a,b)
def ArithmeticCircuit.fullRaw {n : ℕ} (C : ArithmeticCircuit n) : FullRawCircuit:=
  (n,(C.gates.map ArithmeticGate.fullRaw,C.outputs))
lemma full_raw_gate_word_typed {n : ℕ} (g : ArithmeticGate n) :
    fullRawGateWord g.fullRaw=g.encode := by
  cases g <;> simp [ArithmeticGate.fullRaw,fullRawGateWord,fullRawVariable,fullRawConstant,
    fullRawOperation,ArithmeticGate.encode,encodeList,List.flatMap_map,Function.comp_def,
    fullRawRationalWord,rationalEncodingData,encodeRawSigned,encodeRat,encodeInt]
  rename_i cs
  apply congrArg (fun f : ℚ → Word=>cs.flatMap f)
  funext q
  simp [encodeRat,encodeInt]
lemma full_raw_circuit_word_typed {n : ℕ} (C : ArithmeticCircuit n) :
    fullRawCircuitWord C.fullRaw=C.encode := by
  have hFunction : (fun g : ArithmeticGate n=>fullRawGateWord g.fullRaw)=ArithmeticGate.encode:=
    funext full_raw_gate_word_typed
  simp only [fullRawCircuitWord,ArithmeticCircuit.fullRaw,ArithmeticCircuit.encode,encodeList,
    List.length_map,List.flatMap_map,hFunction]
lemma decode_full_raw_gate_code {n : ℕ} (g : ArithmeticGate n) (hNoDiv : circuitGateNoDivision g)
    (rest : Word) :
    decodeFullRawGate (g.encode++rest)=some (g.fullRaw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderMap]
  | constant cs =>
    have hParsed : decoderList decodeRawRational (encodeList encodeRat cs++rest)=
        some (cs.map rationalEncodingData,rest) := by
      apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData cs
      · intro q hq tail
        exact decodeRawRational_encodeRat q tail
      · intro q hq
        simp only [encodeRat,encodeInt,List.length_append,List.length_cons]
        omega
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderMap,hParsed]
  | add a b | sub a b | mul a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderWith,decoderPair]
  | div a b => cases hNoDiv
lemma decode_full_raw_circuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g) (rest : Word) :
    decodeFullRawCircuit (C.encode++rest)=some (C.fullRaw,rest) := by
  have hGates : ∀ tail,decoderList decodeFullRawGate
      (encodeList ArithmeticGate.encode C.gates++tail)=some (C.gates.map ArithmeticGate.fullRaw,tail):=by
    intro tail
    exact decoderList_mapped_code decodeFullRawGate ArithmeticGate.encode ArithmeticGate.fullRaw C.gates
      (fun g hg tail=>decode_full_raw_gate_code g (hNoDiv g hg) tail)
      (fun g _=>arithmeticGate_encode_pos g) tail
  have hOutputs : ∀ tail,decoderList decodeNat (encodeList encodeNat C.outputs++tail)=some (C.outputs,tail):=by
    intro tail
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ tail=>decodeNat_code a tail) (fun a _=>by simp [encodeNat]) tail
  unfold decodeFullRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.fullRaw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates++encodeList encodeNat C.outputs++rest) rest n
    (C.gates.map ArithmeticGate.fullRaw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeFullRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.fullRaw) C.outputs
    · simpa [List.append_assoc] using hGates (encodeList encodeNat C.outputs++rest)
    · exact hOutputs rest
end APSCounting893.Main
end Component_72

section Component_73
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma decode_nat_list_code (xs : List ℕ) (rest : Word) :
    decoderList decodeNat (encodeList encodeNat xs++rest)=some (xs,rest) := by
  have h := decoderList_mapped_code decodeNat encodeNat id xs
    (fun a _ tail => decodeNat_code a tail) (fun a _ => by simp [encodeNat]) rest
  simpa only [List.map_id] using h
lemma decode_full_rational_list_code (xs : List ℚ) (rest : Word) :
    decoderList decodeRawRational (encodeList encodeRat xs++rest)=
      some (xs.map rationalEncodingData,rest) := by
  apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData xs
  · intro q _ tail
    exact decodeRawRational_encodeRat q tail
  · intro q _
    have hn : 0 < (encodeNat q.den).length := by simp [encodeNat]
    simp only [encodeRat,List.length_append]
    omega
lemma coefficient_presentation_rest_code (P : CoefficientPresentation) (rest : Word) :
    coefficientPresentationRest (P.encode++rest)=rest := by
  cases P with
  | rational =>
    simp [CoefficientPresentation.encode,coefficientPresentationRest]
  | number f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,Bool.false_eq_true,if_false,List.drop_succ_cons,
      List.drop_zero,if_true,List.append_assoc]
    rw [decode_full_rational_list_code]
    rfl
  | finite p hp f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,if_true,List.drop_succ_cons,List.drop_zero,List.append_assoc]
    rw [decodeNat_code,Option.getD_some,decode_nat_list_code]
    rfl
end APSCounting893.Main
end Component_73

section Component_74
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def finiteCircuitInputData (x : Word) : ℕ × (List ℕ × Word) :=
  let characteristic := (decodeNat (x.drop 2)).getD (0,[])
  (characteristic.1,(decoderList decodeNat characteristic.2).getD ([],[]))
lemma native_finite_circuit_input_data :
    ComputableTidilyInPolyTime finiteCircuitInputData encBits
      (encPair encNat (encPair (encList encNat) encBits)) := by
  have hDrop := bitsDropWithInput (id' (encIn:=encBits)) (const (2 : ℕ))
  have hChar := optionGetDWithInput (native_decodeNat.comp hDrop) (const (0,[]))
  have hList := native_decoderList encNat decodeNat native_decodeNat
  exact hChar.fst'.prod (optionGetDWithInput (hList.comp hChar.snd') (const ([],[])))
lemma finite_circuit_input_data_typed
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    {n : ℕ} (C : ArithmeticCircuit n) :
    finiteCircuitInputData ([false]++(CoefficientPresentation.finite p hp f hf).encode++C.encode)=
      (p,((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val),C.encode)) := by
  simp only [finiteCircuitInputData,CoefficientPresentation.encode,List.cons_append,List.nil_append,
    List.drop_succ_cons,List.drop_zero,List.append_assoc]
  rw [decodeNat_code,Option.getD_some,decode_nat_list_code]
  rfl
def finiteNaturalRationalData (a : ℕ) : RawRational := ((false,a),1)
lemma native_finite_natural_rational_data :
    ComputableTidilyInPolyTime finiteNaturalRationalData encNat encFullRawRational :=
  ((const false).prod (id' (encIn:=encNat))).prod (const 1)
lemma native_finite_natural_rational_list :
    ComputableTidilyInPolyTime (fun cs : List ℕ => cs.map finiteNaturalRationalData)
      (encList encNat) (encList encFullRawRational) := by
  have hTerm : ComputableTidilyInPolyTime
      (fun z : ℕ × ℕ => finiteNaturalRationalData z.2)
      (encPair encNat encNat) encFullRawRational :=
    native_finite_natural_rational_data.comp (snd encNat encNat)
  exact mapWith hTerm (const (0 : ℕ)) (id' (encIn:=encList encNat))
lemma finite_polynomial_coordinate_encoding (p : ℕ) (f : Polynomial (ZMod p)) :
    (finitePolynomialCoordinateList f).map rationalEncodingData=
      ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)).map finiteNaturalRationalData := by
  simp only [finitePolynomialCoordinateList,List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [rationalEncodingData,finiteNaturalRationalData]
lemma prime_coefficient_presentation_encoding (p : ℕ) (hp : p.Prime) :
    (primeCoefficientPresentation p hp).encode=
      [true]++encodeNat p++encodeList encodeNat [0,1] := by
  letI : Fact p.Prime := ⟨hp⟩
  simp [primeCoefficientPresentation,CoefficientPresentation.encode,Polynomial.natDegree_X,
    List.range_succ,Polynomial.coeff_X,ZMod.val_one,ne_of_gt hp.one_lt]
end APSCounting893.Main
end Component_74

section Component_75
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_binaryListProduct :
    ComputableTidilyInPolyTime (List.prod : List ℕ → ℕ) (encList encNat) encNat := by
  have hq:=fst (encPair (encList encNat) encNat) encNat
  have h:=foldlWith_of_bounded_growth (encA:=encNat) (encL:=encList encNat)
    (encB:=encNat) (par:=fun l : List ℕ=>l) (list:=fun l=>l)
    (step:=fun _ s a=>s*a) id' id' (const 1)
    (binary_mul.comp (hq.snd'.prod (snd _ _)))
    (growth:=fun l=>(encList encNat l).length+1) (.add .self (.const 1))
    (fun l s a ha=>by
      have hh:=length_le_encList_of_mem encNat ha
      simp only [encNat_apply,Nat.size_eq_bits_len] at hh ⊢
      have hm:=Nat.size_mul_le s a
      omega)
  simpa only [←List.prod_eq_foldl] using h
end APSCounting893.Main
end Component_75

section Component_76
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinaryProduct (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).prod
lemma native_boundedBinaryProduct (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinaryProduct n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact native_binaryListProduct.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma list_range_map_prod_fin (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).prod=∏ i : Fin n,f i.val := by
  rw [Fin.prod_univ_eq_prod_range]
  induction n with
  | zero=>simp
  | succ n hn=>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one,Finset.prod_range_succ,hn]
lemma boundedBinaryProduct_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinaryProduct n term x=∏ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinaryProduct
  rw [min_eq_left hn,list_range_map_prod_fin]
end APSCounting893.Main
end Component_76

section Component_77
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def degreeMetadataIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_degreeMetadataIndexWord :
    ComputableTidilyInPolyTime degreeMetadataIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
def degreePrefixProduct (degree : Word × ℕ → ℕ) (q : Word × ℕ) : ℕ :=
  boundedBinaryProduct (fun w=>ofBits (dropFrame w))
    (fun p=>degree (unframe p.1,p.2)) (degreeMetadataIndexWord q)
def degreePrefixSum (degree : Word × ℕ → ℕ) (q : Word × ℕ) : ℕ :=
  boundedBinarySum (fun w=>ofBits (dropFrame w))
    (fun p=>degree (unframe p.1,p.2)) (degreeMetadataIndexWord q)
lemma native_degreePrefixProduct (degree : Word × ℕ → ℕ)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (degreePrefixProduct degree) (encPair encBits encNat) encNat :=
  (native_boundedBinaryProduct _ _ (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
    (hd.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod
      (snd encBits encNat)))).comp native_degreeMetadataIndexWord
lemma native_degreePrefixSum (degree : Word × ℕ → ℕ)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (degreePrefixSum degree) (encPair encBits encNat) encNat :=
  (native_boundedBinarySum _ _ (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
    (hd.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod
      (snd encBits encNat)))).comp native_degreeMetadataIndexWord
def omittedDegreeProduct (n : Word → ℕ) (degree : Word × ℕ → ℕ) (w : Word) : ℕ :=
  boundedBinaryProduct (fun u=>n (unframe u))
    (fun q=>if q.2=ofBits (dropFrame q.1) then 1 else degree (unframe q.1,q.2)) w
lemma native_omittedDegreeProduct (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (omittedDegreeProduct n degree) encBits encNat := by
  have hx:=fst encBits encNat
  have hi:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hx)
  have hValue:=hd.comp ((ComputableTidilyInPolyTime.unframe.comp hx).prod (snd encBits encNat))
  exact native_boundedBinaryProduct _ _ (hn.comp ComputableTidilyInPolyTime.unframe)
    (ite_decide (decide_eq' (snd encBits encNat) hi) (const 1) hValue)
def resultantDegreeMetadata (n : Word → ℕ) (degree : Word × ℕ → ℕ) (x : Word) : ℕ :=
  boundedBinarySum n (fun q=>omittedDegreeProduct n degree (degreeMetadataIndexWord q)) x
lemma native_resultantDegreeMetadata (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (resultantDegreeMetadata n degree) encBits encNat :=
  native_boundedBinarySum _ _ hn ((native_omittedDegreeProduct n degree hn hd).comp native_degreeMetadataIndexWord)
lemma degreePrefixProduct_correct (degree : Word × ℕ → ℕ) (x : Word) (k : ℕ)
    (hk : k ≤ x.length) :
    degreePrefixProduct degree (x,k)=∏ i : Fin k,degree (x,i.val) := by
  have hLen : k ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [degreePrefixProduct,boundedBinaryProduct,degreeMetadataIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,list_range_map_prod_fin]
lemma degree_sum_range_fin (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum=∑ i : Fin n,f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero=>simp
  | succ n hn=>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
      List.sum_nil,add_zero,Finset.sum_range_succ,hn]
lemma degreePrefixSum_correct (degree : Word × ℕ → ℕ) (x : Word) (k : ℕ)
    (hk : k ≤ x.length) :
    degreePrefixSum degree (x,k)=∑ i : Fin k,degree (x,i.val) := by
  have hLen : k ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [degreePrefixSum,boundedBinarySum,degreeMetadataIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,degree_sum_range_fin]
lemma omittedDegreeProduct_frame (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (x : Word) (k : ℕ) (hn : n x ≤ x.length) :
    omittedDegreeProduct n degree (frame x++k.bits)=
      ∏ i : Fin (n x),if i.val=k then 1 else degree (x,i.val) := by
  have hLen : n x ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [omittedDegreeProduct,boundedBinaryProduct,unframe_frame_append,
    dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,list_range_map_prod_fin]
lemma resultantDegreeMetadata_correct (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    resultantDegreeMetadata n degree x=
      ∑ i : Fin (n x),∏ k∈Finset.univ.erase i,degree (x,k.val) := by
  classical
  rw [resultantDegreeMetadata,boundedBinarySum_of_le _ _ x hn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show degreeMetadataIndexWord (x,i.val)=frame x++i.val.bits from rfl,
    omittedDegreeProduct_frame n degree x i.val hn]
  rw [←Finset.prod_erase_mul Finset.univ (fun k : Fin (n x)=>if k.val=i.val then 1 else degree (x,k.val))
    (Finset.mem_univ i)]
  simp only [ite_true,mul_one]
  apply Finset.prod_congr rfl
  intro k hk
  have hNe : k.val≠i.val := fun he=>(Finset.mem_erase.mp hk).1 (Fin.ext he)
  rw [if_neg hNe]
lemma uniform_resultant_degree_metadata_proof
    (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (P S : Word × ℕ → ℕ) (M : Word → ℕ),
      ComputableTidilyInPolyTime P (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime S (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime M encBits encNat ∧
      (∀ (x : Word) (k : ℕ),k ≤ x.length →
        P (x,k)=(∏ i : Fin k,degree (x,i.val)) ∧
        S (x,k)=(∑ i : Fin k,degree (x,i.val))) ∧
      ∀ x,n x ≤ x.length →
        M x=(∑ i : Fin (n x),∏ k∈Finset.univ.erase i,degree (x,k.val)) := by
  exact ⟨degreePrefixProduct degree,degreePrefixSum degree,resultantDegreeMetadata n degree,
    native_degreePrefixProduct degree hd,native_degreePrefixSum degree hd,
    native_resultantDegreeMetadata n degree hn hd,
    (fun x k hk=>⟨degreePrefixProduct_correct degree x k hk,degreePrefixSum_correct degree x k hk⟩),
    fun x hx=>resultantDegreeMetadata_correct n degree x hx⟩
end APSCounting893.Main
end Component_77

section Component_78
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
/-- A binary bound for all implicit monomial coefficient arrays. -/
def parametricParameterBlock (n base : Word → ℕ) (w : Word) : ℕ :=
  boundedKroneckerPower (w,(base w,3*n w+1))+1
/-- Implicit coefficients; the exponentially long arrays are never constructed. -/
def parametricVirtualScalar (n base : Word → ℕ) (q : Word × ℕ) : Bool × ℕ :=
  (false,if q.2%parametricParameterBlock n base q.1=
    boundedKroneckerPower (q.1,(base q.1,q.2/parametricParameterBlock n base q.1+1)) then 1 else 0)
lemma native_parametric_parameter_block (n base : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hb : ComputableTidilyInPolyTime base encBits encNat) :
    ComputableTidilyInPolyTime (parametricParameterBlock n base) encBits encNat := by
  have hPower := native_boundedKroneckerPower.comp
    ((id' (encIn:=encBits)).prod (hb.prod (binary_add' (binary_mul' (const 3) hn) (const 1))))
  exact binary_add' hPower (const 1)
lemma native_parametric_virtual_scalar (n base : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hb : ComputableTidilyInPolyTime base encBits encNat) :
    ComputableTidilyInPolyTime (parametricVirtualScalar n base)
      (encPair encBits encNat) (encPair encBool encNat) := by
  have hx := fst encBits encNat
  have hi := snd encBits encNat
  have hBlock := (native_parametric_parameter_block n base hn hb).comp hx
  have hPower := native_boundedKroneckerPower.comp
    (hx.prod ((hb.comp hx).prod (binary_add' (binary_div' hi hBlock) (const 1))))
  have hCoeff := ite_decide (encB:=encNat) (decide_eq' (binary_mod' hi hBlock) hPower) (const 1) (const 0)
  exact (const false).prod hCoeff
lemma parametric_parameter_block_value (n base : Word → ℕ) (w : Word) (r B : ℕ)
    (hn : n w=r) (hBase : base w=B) (hLength : 3*r+1≤w.length) :
    parametricParameterBlock n base w=B^(3*r+1)+1 := by
  simp only [parametricParameterBlock,hn,hBase,boundedKroneckerPower_of_le w B (3*r+1) hLength]
lemma parametric_virtual_scalar_coefficient (n base : Word → ℕ) (w : Word) (r B j e : ℕ)
    (hn : n w=r) (hBase : base w=B) (hLength : 3*r+1≤w.length)
    (hj : j≤3*r) (he : e<B^(3*r+1)+1) :
    parametricVirtualScalar n base (w,j*(B^(3*r+1)+1)+e)=
      (false,if e=B^(j+1) then 1 else 0) := by
  have hBlock := parametric_parameter_block_value n base w r B hn hBase hLength
  have hBlockPos : 0<B^(3*r+1)+1 := by omega
  have hDiv : (j*(B^(3*r+1)+1)+e)/(B^(3*r+1)+1)=j := by
    rw [Nat.mul_comm j (B^(3*r+1)+1),Nat.mul_add_div hBlockPos]
    simp [Nat.div_eq_of_lt he]
  have hMod : (j*(B^(3*r+1)+1)+e)%(B^(3*r+1)+1)=e := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt he]
  simp only [parametricVirtualScalar,hBlock,hDiv,hMod,hBase,
    boundedKroneckerPower_of_le w B (j+1) (by omega)]
end APSCounting893.Main
end Component_78

section Component_79
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma encodeNat_length_pos (n : ℕ) : 0<(encodeNat n).length := by
  simp [encodeNat]

lemma arithmeticGate_encode_length_pos {n : ℕ} (g : ArithmeticGate n) : 0<g.encode.length := by
  cases g <;> simp [ArithmeticGate.encode,encodeNat]

lemma gates_length_le_flatMap_encode {n : ℕ} (gs : List (ArithmeticGate n)) :
    gs.length≤(gs.flatMap ArithmeticGate.encode).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg:=arithmeticGate_encode_length_pos g
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

lemma circuit_gates_length_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.gates.length≤C.encode.length := by
  have hh:=gates_length_le_flatMap_encode C.gates
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma output_count_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.outputs.length≤C.encode.length := by
  have hh : C.outputs.length≤(C.outputs.flatMap encodeNat).length := by
    induction C.outputs with
    | nil => rfl
    | cons o os ih =>
      have ho:=encodeNat_length_pos o
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma ReducedCircuit.dimension_le_encode (I : ReducedCircuit) : I.n+1≤I.C.encode.length := by
  rw [←I.outputCount]
  exact output_count_le_encode I.C

end APSCounting893.Main
end Component_79

section Component_80
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_common_degree_sample_metadata_proof :
    ∃ (n bound : Word → ℕ) (degree : Word × ℕ → ℕ),
      ComputableTidilyInPolyTime n encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit r) (xs : List ℤ),
        ValidCircuit .rational C →
        let x := C.encode++encodeList encodeInt xs
        n x = r ∧ bound x = 2^(C.gates.length+1) ∧
        (∀ i, i < r+(r+1) → degree (x,i) = 2^(C.gates.length+1)) ∧
        degree (x,r+(r+1)) = 2 := by
  obtain ⟨data,hData,hDataValue⟩ := native_sampled_circuit_input_data
  obtain ⟨D,O,B,hD,hO,hB,hBValue,hDegrees⟩ := circuit_formal_degree_metadata
  let raw : Word → RawCircuit := fun w => (data w).1.1
  have hRaw : ComputableTidilyInPolyTime raw encBits encRawCircuit := hData.fst'.fst'
  let n : Word → ℕ := fun w => (raw w).1
  let bound : Word → ℕ := fun w => B (raw w)
  let degree : Word × ℕ → ℕ := fun q =>
    if q.2 < n q.1+(n q.1+1) then bound q.1 else 2
  have hn : ComputableTidilyInPolyTime n encBits encNat := hRaw.fst'
  have hBound : ComputableTidilyInPolyTime bound encBits encNat := hB.comp hRaw
  have hx := fst encBits encNat
  have hi := snd encBits encNat
  have hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat :=
    ite_decide (binary_lt' hi (binary_add' (hn.comp hx) (binary_add' (hn.comp hx) (const 1))))
      (hBound.comp hx) (const 2)
  refine ⟨n,bound,degree,hn,hBound,hDegree,?_⟩
  intro r C xs hValid
  dsimp only
  let x := C.encode++encodeList encodeInt xs
  have hRawValue : raw x = C.raw :=
    congrArg (fun z : (RawCircuit × Word) × List (Bool × ℕ) => z.1.1)
      (hDataValue r C xs hValid)
  have hnValue : n x = r := by
    change (raw x).1 = r
    rw [hRawValue]
    rfl
  have hBoundValue : bound x = 2^(C.gates.length+1) := by
    change B (raw x) = _
    rw [hRawValue,hBValue]
    simp only [ArithmeticCircuit.raw,List.length_map]
  refine ⟨hnValue,hBoundValue,?_,?_⟩
  · intro i hi
    change (if i < n x+(n x+1) then bound x else 2) = _
    rw [hnValue,hBoundValue,if_pos hi]
  · change (if r+(r+1) < n x+(n x+1) then bound x else 2) = 2
    rw [hnValue,if_neg (lt_irrefl _)]
end APSCounting893.Main
end Component_80

section Component_81
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_general_sampled_scalar_data :
    ∃ scalar : Word × ℕ → Bool × ℕ,
      ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (j : ℕ),
        ValidCircuit .rational C →
        scalar (C.encode++encodeList encodeInt xs,j) =
          (decide (((xs[j]?).getD 0)<0),((xs[j]?).getD 0).natAbs) := by
  obtain ⟨data,hData,hValue⟩ := native_sampled_circuit_input_data
  let scalar : Word × ℕ → Bool × ℕ := fun q => ((data q.1).2[q.2]?).getD (false,0)
  have hScalar : ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) :=
    listGetD_binary (encA:=encPair encBool encNat) (false,0)
      (hData.comp (fst encBits encNat)).snd' (snd encBits encNat)
  refine ⟨scalar,hScalar,?_⟩
  intro n C xs j hValid
  dsimp only [scalar]
  rw [hValue n C xs hValid]
  simp only [List.getElem?_map]
  cases h : xs[j]? <;> simp [h]
end APSCounting893.Main
end Component_81

section Component_82
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedBoxDigitList (n B t : Word → ℕ) (x : Word) : List ℕ:=
  (List.range (min (n x) x.length)).map
    (fun i=>t x/boundedKroneckerPower (x,(B x,i))%B x)
lemma native_boundedBoxDigitList (n B t : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ht : ComputableTidilyInPolyTime t encBits encNat) :
    ComputableTidilyInPolyTime (boundedBoxDigitList n B t) encBits (encList encNat) := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat:=by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,if_pos hx,min_eq_left hx]
    · simp only [Function.comp_apply,if_neg hx,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  have hx:=fst encBits encNat
  have hi:=snd encBits encNat
  have hDigit:=binary_mod' (binary_div' (ht.comp hx)
    (native_boundedKroneckerPower.comp (hx.prod ((hB.comp hx).prod hi)))) (hB.comp hx)
  exact mapWithInput (native_bounded_sum_range.comp hUnary) hDigit
lemma boundedBoxDigitList_correct (n B t : Word → ℕ) (x : Word) (hn : n x ≤ x.length) :
    boundedBoxDigitList n B t x=List.ofFn (fun i : Fin (n x)=>t x/(B x)^i.val%B x) := by
  unfold boundedBoxDigitList
  rw [min_eq_left hn]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_map,List.length_range] at hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [boundedKroneckerPower_of_le x (B x) i (by omega)]
end APSCounting893.Main
end Component_82

section Component_83
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev CircuitCoefficientSourceQuery:=Word × (ℕ × ℕ)
def coefficientSourceWorkWord (q : CircuitCoefficientSourceQuery) : Word:=
  frame (frame q.1++q.2.1.bits)++q.2.2.bits
def coefficientSourceRoot (w : Word) : Word:=unframe (unframe w)
def coefficientSourceRow (w : Word) : ℕ:=ofBits (dropFrame (unframe w))
def coefficientSourceIndex (w : Word) : ℕ:=ofBits (dropFrame w)
lemma native_coefficientSourceWorkWord : ComputableTidilyInPolyTime coefficientSourceWorkWord
    (encPair encBits (encPair encNat encNat)) encBits := by
  have hq:=id' (encIn:=encPair encBits (encPair encNat encNat))
  have hFirst:=bitsAppend ((bitsFrame encBits).comp hq.fst') (natBits.comp hq.snd'.fst')
  exact bitsAppend ((bitsFrame encBits).comp hFirst) (natBits.comp hq.snd'.snd')
lemma native_coefficientSourceRoot : ComputableTidilyInPolyTime coefficientSourceRoot encBits encBits:=
  ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
lemma native_coefficientSourceRow : ComputableTidilyInPolyTime coefficientSourceRow encBits encNat:=
  bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe)
lemma native_coefficientSourceIndex : ComputableTidilyInPolyTime coefficientSourceIndex encBits encNat:=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame

lemma native_circuit_coefficient_source (n B : Word → ℕ) (code : Word → Word)
    (wire : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hCode : ComputableTidilyInPolyTime code encBits encBits)
    (hWire : ComputableTidilyInPolyTime wire (encPair encBits encNat) encNat) :
    ∃ source : CircuitCoefficientSourceQuery → Word,
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (x : Word) (k t : ℕ),n x ≤ x.length →
        source (x,(k,t))=frame (code x++(wire (x,k)).bits)++
          encodeList encodeNat (List.ofFn (fun i : Fin (n x)=>t/(B x)^i.val%B x)) := by
  let nw : Word → ℕ:=fun w=>n (coefficientSourceRoot w)
  let Bw : Word → ℕ:=fun w=>B (coefficientSourceRoot w)
  let values : Word → List ℕ:=boundedBoxDigitList nw Bw coefficientSourceIndex
  let output : Word → Word:=fun w=>
    frame (code (coefficientSourceRoot w)++(wire (coefficientSourceRoot w,coefficientSourceRow w)).bits)++
      encodeList encodeNat (values w)
  have hValues : ComputableTidilyInPolyTime values encBits (encList encNat):=
    native_boundedBoxDigitList nw Bw coefficientSourceIndex
      (hn.comp native_coefficientSourceRoot) (hB.comp native_coefficientSourceRoot) native_coefficientSourceIndex
  have hOutput : ComputableTidilyInPolyTime output encBits encBits:=
    bitsAppend ((bitsFrame encBits).comp (bitsAppend (hCode.comp native_coefficientSourceRoot)
      (natBits.comp (hWire.comp (native_coefficientSourceRoot.prod native_coefficientSourceRow)))))
      ((native_encodeList encNat encodeNat native_encodeNat).comp hValues)
  refine ⟨fun q=>output (coefficientSourceWorkWord q),hOutput.comp native_coefficientSourceWorkWord,?_⟩
  intro x k t hLength
  let w:=coefficientSourceWorkWord (x,(k,t))
  have hRoot : coefficientSourceRoot w=x:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceRoot,unframe_frame_append]
  have hRow : coefficientSourceRow w=k:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceRow,unframe_frame_append,
      dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  have hIndex : coefficientSourceIndex w=t:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceIndex,dropFrame_frame_append,
      ofBits,Nat.foldr_bit_bits]
  have hWorkLength : x.length ≤ w.length:=by
    simp only [w,coefficientSourceWorkWord,List.length_append,length_frame]
    omega
  have hDigits:=boundedBoxDigitList_correct nw Bw coefficientSourceIndex w (by
    change n (coefficientSourceRoot w) ≤ w.length
    rw [hRoot]
    exact hLength.trans hWorkLength)
  have hValuesCorrect : values w=List.ofFn (fun i : Fin (n x)=>t/(B x)^i.val%B x) := by
    dsimp only [nw,Bw] at hDigits
    rw [hRoot,hIndex] at hDigits
    exact hDigits
  change output w=_
  dsimp only [output]
  rw [hRoot,hRow,hValuesCorrect]
end APSCounting893.Main
end Component_83

section Component_84
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def generatorSampleWord {n : ℕ} (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ) : Word :=
  frame (C.encode++encodeList encodeInt xs)++b.bits
def generatorSampleBlock (x : Word) : ℕ := ofBits (dropFrame x)
lemma native_generator_sample_block : ComputableTidilyInPolyTime generatorSampleBlock encBits encNat :=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
lemma generator_sample_word_block {n : ℕ} (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ) :
    generatorSampleBlock (generatorSampleWord C xs b) = b := by
  simp only [generatorSampleBlock,generatorSampleWord,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
lemma native_generator_sample_input_data :
    ∃ (n bound : Word → ℕ) (scalar : Word × ℕ → Bool × ℕ),
      ComputableTidilyInPolyTime n encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit r) (xs : List ℤ) (b : ℕ),
        ValidCircuit .rational C →
        n (generatorSampleWord C xs b) = r ∧
        bound (generatorSampleWord C xs b) = 2^(C.gates.length+1) ∧
        ∀ j : ℕ,scalar (generatorSampleWord C xs b,j) =
          (decide (((xs[j]?).getD 0)<0),((xs[j]?).getD 0).natAbs) := by
  obtain ⟨n,bound,degree,hn,hBound,hDegree,hValue⟩ := native_common_degree_sample_metadata_proof
  obtain ⟨scalar,hScalar,hScalarValue⟩ := native_general_sampled_scalar_data
  refine ⟨n ∘ unframe,bound ∘ unframe,(fun q => scalar (unframe q.1,q.2)),
    hn.comp ComputableTidilyInPolyTime.unframe,hBound.comp ComputableTidilyInPolyTime.unframe,
    hScalar.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod (snd encBits encNat)),?_⟩
  intro r C xs b hValid
  simp only [Function.comp_apply,generatorSampleWord,unframe_frame_append]
  obtain ⟨hN,hD,hRest⟩ := hValue r C xs hValid
  exact ⟨hN,hD,fun j => hScalarValue r C xs j hValid⟩
end APSCounting893.Main
end Component_84

section Component_85
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
/-- Amplify only the query length; no parameter coefficient array is written. -/
def parametricBoxSeed (x : Word) : Word := frame x++frame x
def parametricResultantFormBound (n D : Word → ℕ) (x : Word) : ℕ :=
  D x+boundedKroneckerPower (parametricBoxSeed x,(generatorSampleBlock x,3*n x+1))+
    (n x+(n x+1))+1
def parametricResultantBox (n D : Word → ℕ) (degree : Word × ℕ → ℕ) (x : Word) : ℕ :=
  parametricResultantFormBound n D x*
    resultantDegreeMetadata (fun x => n x+(n x+1)+1) degree x+1
lemma native_parametric_box_seed : ComputableTidilyInPolyTime parametricBoxSeed encBits encBits :=
  bitsAppend (bitsFrame encBits) (bitsFrame encBits)
lemma native_parametric_resultant_form_bound (n D : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hD : ComputableTidilyInPolyTime D encBits encNat) :
    ComputableTidilyInPolyTime (parametricResultantFormBound n D) encBits encNat := by
  have hPow := native_boundedKroneckerPower.comp (native_parametric_box_seed.prod
    (native_generator_sample_block.prod (binary_add' (binary_mul' (const 3) hn) (const 1))))
  exact binary_add' (binary_add' (binary_add' hD hPow) (binary_add' hn (binary_add' hn (const 1)))) (const 1)
lemma native_parametric_resultant_box (n D : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hD : ComputableTidilyInPolyTime D encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (parametricResultantBox n D degree) encBits encNat := by
  have hNN := binary_add' (binary_add' hn (binary_add' hn (const 1))) (const 1)
  exact binary_add' (binary_mul' (native_parametric_resultant_form_bound n D hn hD)
    (native_resultantDegreeMetadata _ degree hNN hd)) (const 1)
lemma parametric_resultant_form_bound_value (n D : Word → ℕ) (x : Word) (r delta B : ℕ)
    (hn : n x=r) (hD : D x=delta) (hB : generatorSampleBlock x=B) (hLength : r≤x.length) :
    parametricResultantFormBound n D x=delta+B^(3*r+1)+(r+(r+1))+1 := by
  have hLen : 3*r+1≤(parametricBoxSeed x).length := by
    simp only [parametricBoxSeed,List.length_append,length_frame]
    omega
  simp only [parametricResultantFormBound,hn,hD,hB,
    boundedKroneckerPower_of_le (parametricBoxSeed x) B (3*r+1) hLen]
lemma parametric_resultant_box_bound (n D : Word → ℕ) (degree : Word × ℕ → ℕ)
    (x : Word) (r delta B : ℕ) (d : Fin (r+(r+1)+1) → ℕ)
    (hn : n x=r) (hD : D x=delta) (hB : generatorSampleBlock x=B)
    (hLength : r+(r+1)+1≤x.length) (hd : ∀ i,degree (x,i.val)=d i) :
    (delta+B^(3*r+1)+(r+(r+1))+1)*(∑ i,∏ j∈Finset.univ.erase i,d j)<
      parametricResultantBox n D degree x := by
  let NN := fun x => n x+(n x+1)+1
  have hNN : NN x=r+(r+1)+1 := by dsimp [NN];rw [hn]
  have hMeta : resultantDegreeMetadata NN degree x=∑ i : Fin (r+(r+1)+1),∏ j∈Finset.univ.erase i,d j := by
    have h := resultantDegreeMetadata_correct NN degree x (by rw [hNN];exact hLength)
    have hm := h.trans (congrArg (fun k : ℕ => ∑ i : Fin k,∏ j∈Finset.univ.erase i,degree (x,j.val)) hNN)
    exact hm.trans (by simp only [hd])
  unfold parametricResultantBox
  rw [parametric_resultant_form_bound_value n D x r delta B hn hD hB (by omega)]
  change _<_*resultantDegreeMetadata NN degree x+1
  rw [hMeta]
  omega
end APSCounting893.Main
end Component_85

section Component_86
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_parametric_resultant_metadata :
    ∃ (N D box : Word → ℕ) (degree : Word × ℕ → ℕ),
      ComputableTidilyInPolyTime N encBits encNat ∧
      ComputableTidilyInPolyTime D encBits encNat ∧
      ComputableTidilyInPolyTime box encBits encNat ∧
      ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit (r+1)) (B : ℕ) (hOutput : C.outputs.length=r+1),
        ValidCircuit .rational C →
        let x := generatorSampleWord C [] B
        let delta := 2^(C.gates.length+1)
        N x=r+(r+1) ∧ D x=delta ∧
        (∀ i,i<r+(r+1) → degree (x,i)=delta) ∧ degree (x,r+(r+1))=2 ∧
        N x+1≤x.length ∧ 6≤x.length ∧
        (delta+B^(3*r+1)+(r+(r+1))+1)*(∑ i : Fin (r+(r+1)+1),
          ∏ j∈Finset.univ.erase i,Fin.lastCases 2 (fun _ : Fin (r+(r+1)) => delta) j)<box x := by
  obtain ⟨n0,D,scalar,hn0,hD,hScalar,hData⟩ := native_generator_sample_input_data
  let n := fun x => n0 x-1
  have hn : ComputableTidilyInPolyTime n encBits encNat := binary_sub' hn0 (const 1)
  let N := fun x => n x+(n x+1)
  let degree := fun q : Word×ℕ => if q.2<N q.1 then D q.1 else 2
  have hN : ComputableTidilyInPolyTime N encBits encNat := binary_add' hn (binary_add' hn (const 1))
  have hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat :=
    ite_decide (binary_lt' (snd encBits encNat) (hN.comp (fst encBits encNat)))
      (hD.comp (fst encBits encNat)) (const 2)
  refine ⟨N,D,parametricResultantBox n D degree,degree,hN,hD,
    native_parametric_resultant_box n D degree hn hD hDegree,hDegree,?_⟩
  intro r C B hOutput hValid
  dsimp only
  let x := generatorSampleWord C [] B
  obtain ⟨hN0,hDv,hSc⟩ := hData (r+1) C [] B hValid
  have hNv : n x=r := by change n0 x-1=r;rw [hN0];omega
  have hNval : N x=r+(r+1) := by dsimp [N];rw [hNv]
  have hDeg (i : ℕ) (hi : i<r+(r+1)) : degree (x,i)=2^(C.gates.length+1) := by
    change (if i<N x then D x else 2)=_
    rw [hNval,if_pos hi]
    exact hDv
  have hLast : degree (x,r+(r+1))=2 := by
    change (if r+(r+1)<N x then D x else 2)=_
    rw [hNval,if_neg (lt_irrefl _)]
  have hOut := output_count_le_encode C
  rw [hOutput] at hOut
  have hCode : 2≤C.encode.length := by
    simp only [ArithmeticCircuit.encode,encodeList,encodeNat,List.length_append,List.length_cons]
    omega
  have hEmpty : 0<(encodeList encodeInt ([] : List ℤ)).length := by simp [encodeList,encodeNat]
  have hLen : r+(r+1)+1≤x.length ∧ 6≤x.length := by
    simp only [x,generatorSampleWord,List.length_append,length_frame]
    omega
  refine ⟨hNval,hDv,hDeg,hLast,by rw [hNval];exact hLen.1,hLen.2,?_⟩
  apply parametric_resultant_box_bound n D degree x r (2^(C.gates.length+1)) B _ hNv hDv
    (generator_sample_word_block C [] B) hLen.1
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.val_last,Fin.lastCases_last] using hLast
  · simpa only [Fin.val_castSucc,Fin.lastCases_castSucc] using hDeg j.val j.isLt
end APSCounting893.Main
end Component_86

section Component_87
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_parametric_normalization_base :
    ∃ base : Word → ℕ,ComputableTidilyInPolyTime base encBits encNat ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit (r+1)) (hOutput : C.outputs.length=r+1),
        ValidCircuit .rational C →
        base C.encode=
          (2^(C.gates.length+1)+(r+(r+1))+2)*
            (∑ i : Fin (r+(r+1)+1),∏ j∈Finset.univ.erase i,
              Fin.lastCases 2 (fun _ : Fin (r+(r+1)) => 2^(C.gates.length+1)) j)+1 := by
  obtain ⟨N,D,box,degree,hN,hD,hBox,hDegree,hData⟩ := native_parametric_resultant_metadata
  let NN := fun x => N x+1
  have hNN : ComputableTidilyInPolyTime NN encBits encNat := binary_add' hN (const 1)
  let seed : Word → Word := fun x => frame (x++encodeList encodeInt ([] : List ℤ))++(1 : ℕ).bits
  have hSeed : ComputableTidilyInPolyTime seed encBits encBits :=
    bitsAppend ((bitsFrame encBits).comp (bitsAppend (id' (encIn:=encBits)) (const (encodeList encodeInt ([] : List ℤ)))))
      (const (1 : ℕ).bits)
  let H := fun x => D x+N x+2
  have hH : ComputableTidilyInPolyTime H encBits encNat := binary_add' (binary_add' hD hN) (const 2)
  let base : Word → ℕ := fun x => H (seed x)*resultantDegreeMetadata NN degree (seed x)+1
  have hBase : ComputableTidilyInPolyTime base encBits encNat :=
    (binary_add' (binary_mul' hH (native_resultantDegreeMetadata NN degree hNN hDegree)) (const 1)).comp hSeed
  refine ⟨base,hBase,?_⟩
  intro r C hOutput hValid
  let y := generatorSampleWord C [] 1
  obtain ⟨hNv,hDv,hDeg,hLast,hLen,hSix,hBound⟩ := hData r C 1 hOutput hValid
  have hNNval : NN y=r+(r+1)+1 := congrArg (fun a : ℕ => a+1) hNv
  have hM : resultantDegreeMetadata NN degree y=
      ∑ i : Fin (r+(r+1)+1),∏ j∈Finset.univ.erase i,degree (y,j.val) :=
    (resultantDegreeMetadata_correct NN degree y hLen).trans
      (congrArg (fun k : ℕ => ∑ i : Fin k,∏ j∈Finset.univ.erase i,degree (y,j.val)) hNNval)
  have hDEq (i : Fin (r+(r+1)+1)) : degree (y,i.val)=
      Fin.lastCases 2 (fun _ : Fin (r+(r+1)) => 2^(C.gates.length+1)) i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.val_last,Fin.lastCases_last] using hLast
    · simpa only [Fin.val_castSucc,Fin.lastCases_castSucc] using hDeg j.val j.isLt
  change (D y+N y+2)*resultantDegreeMetadata NN degree y+1=_
  rw [hDv,hNv,hM]
  simp only [hDEq]
end APSCounting893.Main
end Component_87

section Component_88

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

noncomputable def haltMachine (b : Bool) : OracleMachine where
  states := 1
  alphabet := 0
  tapes := 4
  inputTape := 0
  randomTape := 1
  queryTape := 2
  outputTape := 3
  distinctTapes := by decide
  initial := 0
  transition := fun _ _ => .halt b

lemma haltMachine_answer_one (b : Bool) (A : Language) (x w : Word) :
    (machineRun (haltMachine b) A x w 1).answer = some b := rfl

lemma constant_inOracleP (A : Language) (b : Bool) : InOracleP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, ?_⟩
  intro x
  exact ⟨b, haltMachine_answer_one b A x [], Iff.rfl⟩

lemma constant_inOraclePP (A : Language) (b : Bool) : InOraclePP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, 0, 0, ?_, ?_⟩
  · intro x w hw
    rw [show polyBound 1 0 x.length = 1 by simp [polyBound], haltMachine_answer_one]
    rfl
  · intro x
    simp only [polyBound, pow_zero, mul_one, zero_mul, pow_zero, haltMachine_answer_one]
    cases b <;> simp

lemma constant_inCountingHierarchy (b : Bool) : InCountingHierarchy (fun _ => b = true) := by
  exact ⟨0, constant_inOracleP (fun _ => False) b⟩

lemma constant_atCHLevel (j : ℕ) (b : Bool) : AtCHLevel j (fun _ => b = true) := by
  induction j with
  | zero => exact constant_inOracleP _ b
  | succ j ih => exact ⟨fun _ => b = true, ih, constant_inOraclePP _ b⟩

lemma machineStep_halted (M : OracleMachine) (A : Language) (cfg : MachineConfig M)
    (h : cfg.answer.isSome) : machineStep M A cfg = cfg := by
  simp only [machineStep, if_pos h]

lemma machineRun_succ (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun M A x w (t + 1) = machineStep M A (machineRun M A x w t) := by
  exact Function.iterate_succ_apply' _ _ _

lemma machineRun_halted_persistent (M : OracleMachine) (A : Language) (x w : Word)
    (t s : ℕ) (h : (machineRun M A x w t).answer.isSome) :
    machineRun M A x w (t + s) = machineRun M A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.add_succ]
      rw [machineRun_succ]
      rw [ih, machineStep_halted M A _ h]

end APSCounting893.Main
end Component_88

section Component_89

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

inductive ProgramAction (Q : Type) (a k : ℕ) where
  | step (next : Q) (write : Fin k → TapeSymbol a) (move : Fin k → Move)
  | query (yes no : Q)
  | halt (answer : Bool)

structure FiniteProgram (Q : Type) (a k : ℕ) where
  inputTape : Fin k
  randomTape : Fin k
  queryTape : Fin k
  outputTape : Fin k
  distinctTapes : Function.Injective
    (fun i : Fin 4 => ![inputTape, randomTape, queryTape, outputTape] i)
  initial : Q
  transition : Q → (Fin k → TapeSymbol a) → ProgramAction Q a k

structure ProgramConfig (Q : Type) (a k : ℕ) where
  state : Q
  tapes : Fin k → Tape a
  answer : Option Bool

noncomputable def FiniteProgram.compile {Q : Type} [Fintype Q] {a k : ℕ}
    (P : FiniteProgram Q a k) : OracleMachine where
  states := Fintype.card Q
  alphabet := a
  tapes := k
  inputTape := P.inputTape
  randomTape := P.randomTape
  queryTape := P.queryTape
  outputTape := P.outputTape
  distinctTapes := P.distinctTapes
  initial := Fintype.equivFin Q P.initial
  transition := fun q s => match P.transition ((Fintype.equivFin Q).symm q) s with
    | .step next write move => .step (Fintype.equivFin Q next) write move
    | .query yes no => .query (Fintype.equivFin Q yes) (Fintype.equivFin Q no)
    | .halt b => .halt b

noncomputable def FiniteProgram.compileConfig {Q : Type} [Fintype Q] {a k : ℕ}
    (P : FiniteProgram Q a k) (cfg : ProgramConfig Q a k) : MachineConfig P.compile where
  state := Fintype.equivFin Q cfg.state
  tapes := cfg.tapes
  answer := cfg.answer

noncomputable def FiniteProgram.step {Q : Type} {a k : ℕ}
    (P : FiniteProgram Q a k) (A : Language) (cfg : ProgramConfig Q a k) : ProgramConfig Q a k := by
  classical
  exact if cfg.answer.isSome then cfg else
    match P.transition cfg.state (fun j => (cfg.tapes j).read (cfg.tapes j).head) with
    | .halt b => { cfg with answer := some b }
    | .query yes no =>
        { cfg with state := if A (cfg.tapes P.queryTape).word then yes else no }
    | .step next write move =>
        { cfg with state := next, tapes := fun j => (cfg.tapes j).step (write j) (move j) }

def FiniteProgram.initialConfig {Q : Type} {a k : ℕ}
    (P : FiniteProgram Q a k) (x w : Word) : ProgramConfig Q a k :=
  { state := P.initial
    tapes := fun j => if j = P.inputTape then Tape.input x
      else if j = P.randomTape then Tape.input w else ⟨[], 0⟩
    answer := none }

noncomputable def FiniteProgram.run {Q : Type} {a k : ℕ}
    (P : FiniteProgram Q a k) (A : Language) (x w : Word) (time : ℕ) : ProgramConfig Q a k :=
  (P.step A)^[time] (P.initialConfig x w)

lemma FiniteProgram.compile_step {Q : Type} [Fintype Q] {a k : ℕ}
    (P : FiniteProgram Q a k) (A : Language) (cfg : ProgramConfig Q a k) :
    machineStep P.compile A (P.compileConfig cfg) = P.compileConfig (P.step A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : P.transition q (fun j => (tapes j).read (tapes j).head) with
      | step next write move => simp [machineStep, compile, compileConfig, step, h]
      | query yes no =>
          by_cases hA : A (tapes P.queryTape).word <;>
            simp [machineStep, compile, compileConfig, step, h, hA]
      | halt b => simp [machineStep, compile, compileConfig, step, h]

lemma FiniteProgram.compile_initial {Q : Type} [Fintype Q] {a k : ℕ}
    (P : FiniteProgram Q a k) (x w : Word) :
    APSCounting893.Main.initialConfig P.compile x w = P.compileConfig (P.initialConfig x w) := rfl

lemma FiniteProgram.run_succ {Q : Type} {a k : ℕ}
    (P : FiniteProgram Q a k) (A : Language) (x w : Word) (time : ℕ) :
    P.run A x w (time + 1) = P.step A (P.run A x w time) :=
  Function.iterate_succ_apply' _ _ _

lemma FiniteProgram.compile_run {Q : Type} [Fintype Q] {a k : ℕ}
    (P : FiniteProgram Q a k) (A : Language) (x w : Word) (time : ℕ) :
    machineRun P.compile A x w time = P.compileConfig (P.run A x w time) := by
  induction time with
  | zero => exact P.compile_initial x w
  | succ t ih => rw [machineRun_succ, P.run_succ, ih, P.compile_step]

lemma FiniteProgram.step_step {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) (next : Q)
    (write : Fin k → TapeSymbol a) (move : Fin k → Move) (ha : cfg.answer = none)
    (ht : P.transition cfg.state (fun j => (cfg.tapes j).read (cfg.tapes j).head) =
      .step next write move) :
    P.step A cfg = { cfg with state := next, tapes := fun j => (cfg.tapes j).step (write j) (move j) } := by
  simp [step, ha, ht]

lemma FiniteProgram.step_halt {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) (b : Bool) (ha : cfg.answer = none)
    (ht : P.transition cfg.state (fun j => (cfg.tapes j).read (cfg.tapes j).head) = .halt b) :
    P.step A cfg = { cfg with answer := some b } := by
  simp [step, ha, ht]

noncomputable def FiniteProgram.exec {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) (t : ℕ) : ProgramConfig Q a k := (P.step A)^[t] cfg

lemma FiniteProgram.exec_succ {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) (t : ℕ) :
    P.exec A cfg (t + 1) = P.step A (P.exec A cfg t) := Function.iterate_succ_apply' _ _ _

lemma FiniteProgram.exec_add {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) (t s : ℕ) :
    P.exec A cfg (t + s) = P.exec A (P.exec A cfg t) s := by
  unfold exec
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma FiniteProgram.exec_one {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg : ProgramConfig Q a k) : P.exec A cfg 1 = P.step A cfg := rfl

lemma FiniteProgram.exec_eq_of_step_eq {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (A : Language) (cfg cfg' : ProgramConfig Q a k) (t : ℕ) (ht : 0 < t)
    (h : P.step A cfg = P.step A cfg') : P.exec A cfg t = P.exec A cfg' t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  unfold exec
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h]

end APSCounting893.Main
end Component_89

section Component_90

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma tape_read_nil {a : ℕ} (h i : ℤ) : (Tape.mk [] h : Tape a).read i = .blank := rfl

lemma tape_step_read_self {a : ℕ} (t : Tape a) (s : TapeSymbol a) (m : Move) :
    (t.step s m).read t.head = s := by
  simp [Tape.step, Tape.read]

lemma tape_step_read_ne {a : ℕ} (t : Tape a) (s : TapeSymbol a) (m : Move) (i : ℤ)
    (hi : i ≠ t.head) : (t.step s m).read i = t.read i := by
  simp [Tape.step, Tape.read, Ne.symm hi]

lemma tape_step_head_stay {a : ℕ} (t : Tape a) (s : TapeSymbol a) :
    (t.step s .stay).head = t.head := by simp [Tape.step]

lemma tape_step_head_left {a : ℕ} (t : Tape a) (s : TapeSymbol a) :
    (t.step s .left).head = t.head - 1 := by simp [Tape.step, sub_eq_add_neg]

lemma tape_step_head_right {a : ℕ} (t : Tape a) (s : TapeSymbol a) :
    (t.step s .right).head = t.head + 1 := rfl

lemma tape_read_eq_of_cells_eq {a : ℕ} (t u : Tape a) (h : t.cells = u.cells) (i : ℤ) :
    t.read i = u.read i := by simp only [Tape.read, h]

lemma tape_input_nil {a : ℕ} (i : ℤ) : (Tape.input (a := a) []).read i = .blank := rfl

lemma tape_read_of_uniform {a : ℕ} (t : Tape a) (i : ℤ) (s : TapeSymbol a)
    (hin : (i, s) ∈ t.cells)
    (hc : ∀ p ∈ t.cells, p.1 = i → p.2 = s) : t.read i = s := by
  unfold Tape.read
  cases h : t.cells.find? (fun p => p.1 == i) with
  | none =>
      have hn := List.find?_eq_none.mp h (i, s) hin
      simp at hn
  | some p =>
      have hp := List.mem_of_find?_eq_some h
      have hi : p.1 = i := by simpa using List.find?_some h
      simpa using hc p hp hi

lemma tape_read_blank_of_absent {a : ℕ} (t : Tape a) (i : ℤ)
    (h : ∀ p ∈ t.cells, p.1 ≠ i) : t.read i = .blank := by
  have hf : t.cells.find? (fun p => p.1 == i) = none := by
    apply List.find?_eq_none.mpr
    intro p hp
    simpa using h p hp
  simp [Tape.read, hf]

lemma tape_input_read {a : ℕ} (w : Word) (i : ℕ) :
    (Tape.input (a := a) w).read (i + 1) =
      if h : i < w.length then .bit w[i] else .blank := by
  classical
  by_cases hi : i < w.length
  · rw [dif_pos hi]
    apply tape_read_of_uniform
    · apply List.mem_map.mpr
      exact ⟨(w[i], i), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi), by simp⟩
    · intro p hp hpi
      obtain ⟨⟨b, j⟩, hj, rfl⟩ := List.mem_map.mp hp
      have hji : j = i := by simpa using hpi
      subst j
      have hb : w[i]? = some b := List.mk_mem_zipIdx_iff_getElem?.mp hj
      rw [List.getElem?_eq_getElem hi] at hb
      exact congrArg (TapeSymbol.bit (a := a)) (Option.some.inj hb).symm
  · rw [dif_neg hi]
    apply tape_read_blank_of_absent
    intro p hp hpi
    obtain ⟨⟨b, j⟩, hj, rfl⟩ := List.mem_map.mp hp
    have hji : j = i := by simpa using hpi
    subst j
    have hb : w[i]? = some b := List.mk_mem_zipIdx_iff_getElem?.mp hj
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)] at hb
    cases hb

lemma tapeSymbol_bits_prefix {a : ℕ} (w : Word) (ss : List (TapeSymbol a)) :
    TapeSymbol.bits (w.map TapeSymbol.bit ++ .blank :: ss) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [TapeSymbol.bits] using congrArg (List.cons b) ih

lemma bits_map_range {a : ℕ} (f : ℕ → TapeSymbol a) (w : Word) (N : ℕ)
    (hN : w.length < N) (hf : ∀ i (hi : i < w.length), f i = .bit w[i])
    (hblank : f w.length = .blank) :
    TapeSymbol.bits ((List.range N).map f) = w := by
  have hp : (List.range w.length).map f = w.map TapeSymbol.bit := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simpa using hf i (by simpa using hi)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hN
  rw [show N = w.length + (r + 1) by omega, List.range_add, List.map_append, hp, List.range_succ_eq_map]
  simp only [List.map_cons, Nat.add_zero, hblank]
  apply tapeSymbol_bits_prefix

lemma tape_extent_init_le {a : ℕ} (cells : List (ℤ × TapeSymbol a)) (m : ℕ) :
    m ≤ cells.foldl (fun r p => max r (p.1.natAbs + 2)) m := by
  induction cells generalizing m with
  | nil => rfl
  | cons p cells ih =>
      exact (Nat.le_max_left _ _).trans (ih _)

lemma tape_extent_cell_le {a : ℕ} (cells : List (ℤ × TapeSymbol a)) (m : ℕ)
    (p : ℤ × TapeSymbol a) (hp : p ∈ cells) :
    p.1.natAbs + 2 ≤ cells.foldl (fun r p => max r (p.1.natAbs + 2)) m := by
  induction cells generalizing m with
  | nil => simp at hp
  | cons q cells ih =>
      obtain rfl | hp := List.mem_cons.mp hp
      · exact (Nat.le_max_right _ _).trans (tape_extent_init_le cells _)
      · exact ih _ hp

lemma tape_extent_of_read_ne_blank {a : ℕ} (t : Tape a) (i : ℤ)
    (h : t.read i ≠ .blank) :
    i.natAbs + 2 ≤ t.cells.foldl (fun r p => max r (p.1.natAbs + 2)) 1 := by
  cases hf : t.cells.find? (fun p => p.1 == i) with
  | none => simp [Tape.read, hf] at h
  | some p =>
      have hi : p.1 = i := by simpa using List.find?_some hf
      simpa [hi] using tape_extent_cell_le t.cells 1 p (List.mem_of_find?_eq_some hf)

lemma tape_word_of_reads {a : ℕ} (t : Tape a) (w : Word)
    (h : ∀ i : ℕ, t.read (i + 1) = if hi : i < w.length then .bit w[i] else .blank) :
    t.word = w := by
  unfold Tape.word
  simp only [bind_pure_comp]
  change TapeSymbol.bits (List.map (fun i : ℤ => t.read (i + 1))
    (List.map (fun i : ℕ => (i : ℤ)) (List.range _))) = w
  rw [List.map_map]
  apply bits_map_range
  · cases w with
    | nil => exact tape_extent_init_le t.cells 1
    | cons b w =>
        have hr : t.read ((w.length : ℤ) + 1) ≠ .blank := by
          rw [h w.length, dif_pos (by simp)]
          intro hbad; cases hbad
        have he := tape_extent_of_read_ne_blank t ((w.length : ℤ) + 1) hr
        have habs : ((w.length : ℤ) + 1).natAbs = w.length + 1 := by omega
        rw [habs] at he
        simp only [List.length_cons]
        omega
  · intro i hi
    dsimp only [Function.comp_apply]
    rw [h, dif_pos hi]
  · dsimp only [Function.comp_apply]
    rw [h, dif_neg (by omega)]

lemma tape_input_word {a : ℕ} (w : Word) : (Tape.input (a := a) w).word = w :=
  tape_word_of_reads _ w (tape_input_read w)

lemma tape_step_same_reads {a : ℕ} (t : Tape a) (m : Move) (i : ℤ) :
    (t.step (t.read t.head) m).read i = t.read i := by
  by_cases h : i = t.head
  · subst i; exact tape_step_read_self ..
  · exact tape_step_read_ne t _ m i h


lemma tape_input_read_of_getElem {a : ℕ} (w : Word) (i : ℕ) (b : Bool)
    (hb : w[i]? = some b) : (Tape.input (a := a) w).read (i + 1) = .bit b := by
  have hi : i < w.length := List.getElem?_eq_some_iff.mp hb |>.1
  rw [tape_input_read, dif_pos hi]
  rw [List.getElem?_eq_getElem hi] at hb
  exact congrArg (TapeSymbol.bit (a := a)) (Option.some.inj hb)

end APSCounting893.Main
end Component_90

section Component_91
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

inductive OutputOracleControl (Q : Type) where
  | running (q : Q)
  | answer (b : Bool)
  deriving DecidableEq,Fintype

def ProgramQueryUnused {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) : Prop :=
  ∀ q read,match P.transition q read with
    | .step _ write move => write P.queryTape=read P.queryTape ∧ move P.queryTape=.stay
    | .query _ _ => False
    | .halt _ => True

def blankQueryRead {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (read : Fin k → TapeSymbol a) (j : Fin k) : TapeSymbol a :=
  if j=P.queryTape then .blank else read j

noncomputable def outputOracleProgram {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) :
    FiniteProgram (OutputOracleControl Q) a k where
  inputTape:=P.inputTape
  randomTape:=P.randomTape
  queryTape:=P.queryTape
  outputTape:=P.outputTape
  distinctTapes:=P.distinctTapes
  initial:=.running P.initial
  transition:=fun q read => match q with
    | .answer b => .halt b
    | .running q => match P.transition q (blankQueryRead P read) with
      | .halt _ => .query (.answer true) (.answer false)
      | .query yes no => .query (.running yes) (.running no)
      | .step next write move =>
        .step (.running next)
          (fun j => if j=P.queryTape then write P.outputTape else write j)
          (fun j => if j=P.queryTape then move P.outputTape else move j)

structure OutputOracleRelated {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (s : ProgramConfig (OutputOracleControl Q) a k) (t : ProgramConfig Q a k) : Prop where
  state : s.state=.running t.state
  sourceAnswer : t.answer=none
  targetAnswer : s.answer=none
  otherTape : ∀ j,j≠P.queryTape → s.tapes j=t.tapes j
  sourceQuery : ∀ z,(t.tapes P.queryTape).read z=.blank
  mirror : s.tapes P.queryTape=s.tapes P.outputTape

lemma outputOracle_distinct {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) :
    P.queryTape≠P.outputTape ∧ P.queryTape≠P.inputTape ∧ P.queryTape≠P.randomTape ∧
      P.outputTape≠P.inputTape ∧ P.outputTape≠P.randomTape := by
  have h := P.distinctTapes
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro heq
  · have := h (a₁:=2) (a₂:=3) heq
    have hv := congrArg Fin.val this
    norm_num at hv
  · have := h (a₁:=2) (a₂:=0) heq
    have hv := congrArg Fin.val this
    norm_num at hv
  · have := h (a₁:=2) (a₂:=1) heq
    have hv := congrArg Fin.val this
    norm_num at hv
  · have := h (a₁:=3) (a₂:=0) heq
    have hv := congrArg Fin.val this
    norm_num at hv
  · have := h (a₁:=3) (a₂:=1) heq
    have hv := congrArg Fin.val this
    norm_num at hv

lemma OutputOracleRelated.read {Q : Type} {a k : ℕ} {P : FiniteProgram Q a k}
    {s : ProgramConfig (OutputOracleControl Q) a k} {t : ProgramConfig Q a k}
    (h : OutputOracleRelated P s t) :
    blankQueryRead P (fun j => (s.tapes j).read (s.tapes j).head)=
      (fun j => (t.tapes j).read (t.tapes j).head) := by
  funext j
  by_cases hj : j=P.queryTape
  · subst j
    simp [blankQueryRead,h.sourceQuery]
  · simp [blankQueryRead,hj,h.otherTape j hj]

lemma outputOracle_initial_related {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (x : Word) :
    OutputOracleRelated P ((outputOracleProgram P).initialConfig x []) (P.initialConfig x []) := by
  rcases outputOracle_distinct P with ⟨hqo,hqi,hqr,hoi,hor⟩
  refine ⟨rfl,rfl,rfl,fun _ _ => rfl,?_,?_⟩
  · intro z
    simp [FiniteProgram.initialConfig,hqi,hqr,Tape.read]
  · simp [FiniteProgram.initialConfig,outputOracleProgram,hqi,hqr,hoi,hor]

end APSCounting893.Main
end Component_91

section Component_92
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma outputOracle_step_related {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (hu : ProgramQueryUnused P) (A : Language)
    (s : ProgramConfig (OutputOracleControl Q) a k) (t : ProgramConfig Q a k)
    (h : OutputOracleRelated P s t) (hnext : (P.step (fun _ => False) t).answer=none) :
    OutputOracleRelated P ((outputOracleProgram P).step A s) (P.step (fun _ => False) t) := by
  let read := fun j => (t.tapes j).read (t.tapes j).head
  cases ht : P.transition t.state read with
  | halt b =>
    rw [P.step_halt _ _ b h.sourceAnswer ht] at hnext
    contradiction
  | query yes no =>
    have hb := hu t.state read
    rw [ht] at hb
    exact hb.elim
  | step next write move =>
    have hb := hu t.state read
    rw [ht] at hb
    have hwblank : write P.queryTape=.blank := hb.1.trans (h.sourceQuery _)
    let sw := fun j => if j=P.queryTape then write P.outputTape else write j
    let sm := fun j => if j=P.queryTape then move P.outputTape else move j
    have htr : (outputOracleProgram P).transition s.state
        (fun j => (s.tapes j).read (s.tapes j).head)=.step (.running next) sw sm := by
      simp only [outputOracleProgram,h.state]
      rw [h.read,ht]
    rw [(outputOracleProgram P).step_step A s (.running next) sw sm h.targetAnswer htr,
      P.step_step (fun _ => False) t next write move h.sourceAnswer ht]
    refine ⟨rfl,h.sourceAnswer,h.targetAnswer,?_,?_,?_⟩
    · intro j hj
      simp only [sw,sm,if_neg hj,h.otherTape j hj]
    · intro z
      by_cases hz : z=(t.tapes P.queryTape).head
      · subst z
        rw [tape_step_read_self,hwblank]
      · rw [tape_step_read_ne _ _ _ _ hz,h.sourceQuery]
    · have hoq := (outputOracle_distinct P).1.symm
      change (s.tapes P.queryTape).step (sw P.queryTape) (sm P.queryTape)=
        (s.tapes P.outputTape).step (sw P.outputTape) (sm P.outputTape)
      simp only [sw,sm,if_pos rfl,if_neg hoq,h.mirror]

lemma outputOracle_run_related {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (hu : ProgramQueryUnused P) (A : Language) (x : Word) (T : ℕ)
    (hT : ∀ t ≤ T,(P.run (fun _ => False) x [] t).answer=none) :
    OutputOracleRelated P ((outputOracleProgram P).run A x [] T) (P.run (fun _ => False) x [] T) := by
  induction T with
  | zero => exact outputOracle_initial_related P x
  | succ T ih =>
    rw [FiniteProgram.run_succ,FiniteProgram.run_succ]
    apply outputOracle_step_related P hu A _ _
      (ih (fun t ht => hT t (by omega)))
    simpa only [FiniteProgram.run_succ] using hT (T+1) le_rfl

end APSCounting893.Main
end Component_92

section Component_93
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma finiteProgram_run_halted {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (A : Language)
    (x w : Word) (t s : ℕ) (h : (P.run A x w t).answer.isSome) :
    P.run A x w (t+s)=P.run A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.add_succ,FiniteProgram.run_succ,ih]
    simp only [FiniteProgram.step,h,ite_true]

lemma outputOracle_halt_answer {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (A : Language)
    (s : ProgramConfig (OutputOracleControl Q) a k) (t : ProgramConfig Q a k)
    (h : OutputOracleRelated P s t) (b : Bool)
    (ht : P.transition t.state (fun j => (t.tapes j).read (t.tapes j).head)=.halt b) :
    (((outputOracleProgram P).step A)^[2] s).answer=
      some (@decide (A (t.tapes P.outputTape).word) (Classical.propDecidable _)) := by
  classical
  have hquery : (s.tapes P.queryTape).word=(t.tapes P.outputTape).word := by
    rw [h.mirror,h.otherTape _ (outputOracle_distinct P).1.symm]
  have htr : (outputOracleProgram P).transition s.state
      (fun j => (s.tapes j).read (s.tapes j).head)=.query (.answer true) (.answer false) := by
    simp only [outputOracleProgram,h.state]
    rw [h.read,ht]
  change ((outputOracleProgram P).step A ((outputOracleProgram P).step A s)).answer=_
  simp only [FiniteProgram.step,h.targetAnswer,Option.isSome_none,Bool.false_eq_true,ite_false,htr]
  by_cases ha : A (t.tapes P.outputTape).word
  · simp [outputOracleProgram,hquery,ha]
  · simp [outputOracleProgram,hquery,ha]

lemma finiteProgram_first_halt {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (x : Word)
    (T : ℕ) (hT : (P.run (fun _ => False) x [] T).answer.isSome) :
    ∃ t b,t+1 ≤ T ∧
      (∀ u ≤ t,(P.run (fun _ => False) x [] u).answer=none) ∧
      P.transition (P.run (fun _ => False) x [] t).state
        (fun j => ((P.run (fun _ => False) x [] t).tapes j).read
          ((P.run (fun _ => False) x [] t).tapes j).head)=.halt b ∧
      (P.run (fun _ => False) x [] t).tapes=(P.run (fun _ => False) x [] T).tapes := by
  have hex : ∃ t,(P.run (fun _ => False) x [] t).answer.isSome := ⟨T,hT⟩
  let tau:=Nat.find hex
  have htau : (P.run (fun _ => False) x [] tau).answer.isSome := Nat.find_spec hex
  have hle : tau ≤ T := Nat.find_min' hex hT
  have hbefore : ∀ u < tau,(P.run (fun _ => False) x [] u).answer=none := by
    intro u hu
    have hn := Nat.find_min hex hu
    cases ha : (P.run (fun _ => False) x [] u).answer <;> simp_all
  have hpos : 0 < tau := by
    by_contra hn
    have heq : tau=0 := by omega
    simp [heq,FiniteProgram.run,FiniteProgram.initialConfig] at htau
  obtain ⟨t,heq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hnone := hbefore t (by omega)
  have hpersist := finiteProgram_run_halted P (fun _ => False) x [] tau (T-tau) htau
  rw [Nat.add_sub_of_le hle] at hpersist
  rw [heq,FiniteProgram.run_succ] at htau hpersist
  cases htr : P.transition (P.run (fun _ => False) x [] t).state
      (fun j => ((P.run (fun _ => False) x [] t).tapes j).read
        ((P.run (fun _ => False) x [] t).tapes j).head) with
  | step next write move => simp [FiniteProgram.step,hnone,htr] at htau
  | query yes no => simp [FiniteProgram.step,hnone,htr] at htau
  | halt b =>
    refine ⟨t,b,by omega,fun u hu => hbefore u (by omega),htr,?_⟩
    rw [P.step_halt _ _ b hnone htr] at hpersist
    exact (congrArg ProgramConfig.tapes hpersist).symm

end APSCounting893.Main
end Component_93

section Component_94
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma finiteProgram_run_add {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (A : Language)
    (x w : Word) (t s : ℕ) :
    P.run A x w (t+s)=(P.step A)^[s] (P.run A x w t) := by
  unfold FiniteProgram.run
  rw [Nat.add_comm,Function.iterate_add_apply]

lemma outputOracleProgram_computation {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k)
    (hu : ProgramQueryUnused P) (A : Language) (x : Word) (T : ℕ)
    (hT : (P.run (fun _ => False) x [] T).answer.isSome) :
    ((outputOracleProgram P).run A x [] (T+1)).answer=
      some (@decide (A ((P.run (fun _ => False) x [] T).tapes P.outputTape).word)
        (Classical.propDecidable _)) := by
  classical
  obtain ⟨t,b,ht,hbefore,hhalt,htapes⟩ := finiteProgram_first_halt P x T hT
  have hrel := outputOracle_run_related P hu A x t hbefore
  have ha := outputOracle_halt_answer P A _ _ hrel b hhalt
  rw [htapes] at ha
  have hrun : ((outputOracleProgram P).run A x [] (t+2)).answer=
      some (@decide (A ((P.run (fun _ => False) x [] T).tapes P.outputTape).word)
        (Classical.propDecidable _)) := by
    rw [finiteProgram_run_add]
    exact ha
  have his : ((outputOracleProgram P).run A x [] (t+2)).answer.isSome := by rw [hrun];rfl
  have htime : t+2 ≤ T+1 := by omega
  have hpersist := finiteProgram_run_halted (outputOracleProgram P) A x [] (t+2)
    (T+1-(t+2)) his
  rw [Nat.add_sub_of_le htime] at hpersist
  rw [hpersist]
  exact hrun

end APSCounting893.Main
end Component_94

section Component_95

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

structure TapePrefix {a : ℕ} (t : Tape a) (w : Word) : Prop where
  head : t.head = (w.length + 1 : ℕ)
  read : ∀ j : ℕ, t.read (j + 1) =
    if h : j < w.length then .bit w[j] else .blank

lemma TapePrefix.word {a : ℕ} {t : Tape a} {w : Word} (h : TapePrefix t w) :
    t.word = w := tape_word_of_reads t w h.read

lemma TapePrefix.append {a : ℕ} {t : Tape a} {w : Word} (h : TapePrefix t w) (b : Bool) :
    TapePrefix (t.step (.bit b) .right) (w ++ [b]) := by
  constructor
  · simp [Tape.step, h.head]
  · intro j
    by_cases hj : j = w.length
    · subst j
      rw [show (w.length : ℤ) + 1 = t.head by simpa using h.head.symm,
        tape_step_read_self]
      simp
    · have hjhead : (j : ℤ) + 1 ≠ t.head := by rw [h.head]; exact_mod_cast (by omega : j + 1 ≠ w.length + 1)
      rw [tape_step_read_ne t _ _ _ hjhead, h.read]
      by_cases hlt : j < w.length
      · have hlt' : j < (w ++ [b]).length := by simp; omega
        rw [dif_pos hlt, dif_pos hlt', List.getElem_append_left hlt]
      · have hlt' : ¬ j < (w ++ [b]).length := by simp; omega
        rw [dif_neg hlt, dif_neg hlt']

lemma TapePrefix.stay {a : ℕ} {t : Tape a} {w : Word} (h : TapePrefix t w) :
    TapePrefix (t.step (t.read t.head) .stay) w := by
  constructor
  · simpa [Tape.step] using h.head
  · intro j
    rw [tape_step_same_reads, h.read]

lemma tapePrefix_initial : TapePrefix ((Tape.mk [] 0 : Tape 0).step .blank .right) [] := by
  constructor
  · rfl
  · intro j
    rw [tape_step_read_ne]
    · rfl
    · change (j : ℤ) + 1 ≠ 0
      omega

end APSCounting893.Main
end Component_95

section Component_96
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def nativeSymbol (b : Option Bool) : TapeSymbol 2:=match b with | none=>.blank | some b=>.bit b
def readNativeSymbol : TapeSymbol 2 → Option Bool | .bit b=>some b | _=>none
@[simp] lemma read_nativeSymbol (b : Option Bool) : readNativeSymbol (nativeSymbol b)=b := by cases b <;> rfl

def nativeMove : SignType → Move | .neg=>.left | .zero=>.stay | .pos=>.right

def moveOffset : Move → ℤ | .left=>-1 | .stay=>0 | .right=>1
@[simp] lemma nativeMove_offset (m : SignType) : moveOffset (nativeMove m)=(m.cast:ℤ) := by cases m <;> rfl

def nativeInputMove (s : TapeSymbol 2) : SignType → Move
  | .neg=>if s=.extra 0 then .stay else .left
  | .zero=>.stay
  | .pos=>if s=.extra 1 then .stay else .right

def nativeWorkTape {k : ℕ} (j : Fin k) : Fin (k+4):=⟨j.val+4,by omega⟩

lemma nativeWorkTape_injective (k : ℕ) : Function.Injective (@nativeWorkTape k) := by
  intro i j h
  apply Fin.ext
  have hh:=congrArg Fin.val h
  dsimp [nativeWorkTape] at hh
  omega

lemma nativeWorkTape_ne_small {k : ℕ} (j : Fin k) (i : ℕ) (hi : i<4) : nativeWorkTape j≠Fin.ofNat (k+4) i := by
  intro h
  have hv:=congrArg Fin.val h
  change j.val+4=i%(k+4) at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

inductive NativeControl (Q : Type) where
  | markLeft | scanRight | scanLeft | simulate (state : Option Q) (last : Bool)
  deriving DecidableEq,Fintype

def nativeWrites {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) (j : Fin (k+4)) : TapeSymbol 2 :=
  if hj : 4≤j.val then
    match (act.workTapes ⟨j.val-4,by have hh:=j.isLt;omega⟩).1 with
    | none=>s j
    | some b=>nativeSymbol b
  else if j=3 then match act.output with | none=>s j | some b=>.bit b
  else s j

def nativeMoves {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) (j : Fin (k+4)) : Move :=
  if hj : 4≤j.val then nativeMove (act.workTapes ⟨j.val-4,by have hh:=j.isLt;omega⟩).2
  else if j=0 then nativeInputMove (s 0) act.inputTape
  else if j=3 then if act.output.isSome then .right else .stay
  else .stay

noncomputable def nativeProgram {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q)
    (answerFromOutput : Bool) : FiniteProgram (NativeControl Q) 2 (k+4) where
  inputTape:=0
  randomTape:=1
  queryTape:=2
  outputTape:=3
  distinctTapes:=by
    intro i j h
    have hv:=congrArg Fin.val h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | (norm_num [Nat.mod_eq_of_lt (show 0<k+4 by omega),Nat.mod_eq_of_lt (show 1<k+4 by omega),Nat.mod_eq_of_lt (show 2<k+4 by omega),Nat.mod_eq_of_lt (show 3<k+4 by omega)] at hv)
  initial:=.markLeft
  transition:=fun q s=>match q with
    | .markLeft=>.step .scanRight (fun j=>if j=0 then .extra 0 else s j) (fun j=>if j=0 then .right else .stay)
    | .scanRight=>match s 0 with
      | .bit _=>.step .scanRight s (fun j=>if j=0 then .right else .stay)
      | _=>.step .scanLeft (fun j=>if j=0 then .extra 1 else s j) (fun j=>if j=0 then .left else .stay)
    | .scanLeft=>if s 0=.extra 0 then
        .step (.simulate (some tm.q₀) false) s (fun j=>if j=0 ∨ j=3 then .right else .stay)
      else .step .scanLeft s (fun j=>if j=0 then .left else .stay)
    | .simulate none last=>.halt (if answerFromOutput then last else true)
    | .simulate (some q) last=>
      let act:=tm.tr q (readNativeSymbol (s 0)) (fun j=>readNativeSymbol (s (nativeWorkTape j)))
      .step (.simulate act.state (act.output.getD last))
        (nativeWrites act s) (nativeMoves act s)

structure NativeInputTape {k : ℕ} {Q : Type} {x : Word} (t : Tape 2) (cfg : Turing.Cfg k Bool Q x) : Prop where
  head : t.head=cfg.inputPos.val
  left : t.read 0=.extra 0
  right : t.read (x.length+1)=.extra 1
  bits : ∀ (i : ℕ) (hi : i<x.length),t.read (i+1)=.bit x[i]

structure NativeRepresentation {k : ℕ} {Q : Type} {x : Word}
    (pc : ProgramConfig (NativeControl Q) 2 (k+4)) (cfg : Turing.Cfg k Bool Q x) : Prop where
  state : pc.state=.simulate cfg.state (cfg.output.getLastD false)
  answer : pc.answer=none
  input : NativeInputTape (pc.tapes 0) cfg
  workHead : ∀ j,(pc.tapes (nativeWorkTape j)).head=cfg.workTapePos j
  workRead : ∀ j p,(pc.tapes (nativeWorkTape j)).read p=nativeSymbol (cfg.workTapes j p)
  output : TapePrefix (pc.tapes 3) cfg.output

end APSCounting893.Main
end Component_96

section Component_97
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma nativeProgram_query_unused {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool) :
    ProgramQueryUnused (nativeProgram tm mode) := by
  have h20 : (2 : Fin (k+4))≠0 := by
    intro h
    have hv:=congrArg Fin.val h
    norm_num [Nat.mod_eq_of_lt (show 2<k+4 by omega),Nat.mod_eq_of_lt (show 0<k+4 by omega)] at hv
  have h23 : (2 : Fin (k+4))≠3 := by
    intro h
    have hv:=congrArg Fin.val h
    norm_num [Nat.mod_eq_of_lt (show 2<k+4 by omega),Nat.mod_eq_of_lt (show 3<k+4 by omega)] at hv
  have hval : (2 : Fin (k+4)).val=2 := by
    change 2%(k+4)=2
    exact Nat.mod_eq_of_lt (by omega)
  have hmod : 2%(k+4)=2 := Nat.mod_eq_of_lt (by omega)
  intro q read
  cases q with
  | markLeft => simp [nativeProgram,h20]
  | scanRight => cases hr : read 0 <;> simp [nativeProgram,hr,h20]
  | scanLeft => by_cases hr : read 0=.extra 0 <;> simp [nativeProgram,hr,h20,h23]
  | simulate state last =>
    cases state with
    | none => trivial
    | some q => simp [nativeProgram,nativeWrites,nativeMoves,h20,h23,hval,hmod]

end APSCounting893.Main
end Component_97

section Component_98
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

structure NativeSetup {Q : Type} {k : ℕ} (pc : ProgramConfig (NativeControl Q) 2 (k+4)) (x : Word)
    (rightMarked : Bool) : Prop where
  left : (pc.tapes 0).read 0=.extra 0
  right : (pc.tapes 0).read (x.length+1)=if rightMarked then .extra 1 else .blank
  bits : ∀ (i : ℕ) (hi : i<x.length),(pc.tapes 0).read (i+1)=.bit x[i]
  otherHead : ∀ j,j≠0 → (pc.tapes j).head=0
  otherRead : ∀ j,j≠0 → ∀ p,(pc.tapes j).read p=.blank

lemma NativeSetup.transport {Q : Type} {k : ℕ} {pc out : ProgramConfig (NativeControl Q) 2 (k+4)}
    {x : Word} {mark : Bool} (h : NativeSetup pc x mark)
    (hhead : ∀ j,j≠0 → (out.tapes j).head=(pc.tapes j).head)
    (hread : ∀ j p,(out.tapes j).read p=(pc.tapes j).read p) : NativeSetup out x mark := by
  constructor
  · rw [hread];exact h.left
  · rw [hread];exact h.right
  · intro i hi;rw [hread];exact h.bits i hi
  · intro j hj;rw [hhead j hj];exact h.otherHead j hj
  · intro j hj p;rw [hread];exact h.otherRead j hj p

lemma native_blank_tape_start (t : Tape 2) (hhead : t.head=0) (hread : ∀ p,t.read p=.blank) :
    TapePrefix (t.step (t.read t.head) .right) [] := by
  constructor
  · simp [Tape.step,hhead]
  · intro j
    rw [tape_step_same_reads,hread]
    simp

end APSCounting893.Main
end Component_98

section Component_99
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_initial_input {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool) (x : Word) :
    ((nativeProgram tm mode).initialConfig x []).tapes 0=Tape.input x := by
  simp [FiniteProgram.initialConfig,nativeProgram]

lemma native_initial_other {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool) (x : Word)
    (j : Fin (k+4)) (hj : j≠0) :
    (((nativeProgram tm mode).initialConfig x []).tapes j).head=0 ∧
      ∀ p,(((nativeProgram tm mode).initialConfig x []).tapes j).read p=.blank := by
  simp [FiniteProgram.initialConfig,nativeProgram,hj,Tape.input,Tape.read]

lemma native_mark_left {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) :
    let out:=(nativeProgram tm mode).run A x [] 1
    out.state=.scanRight ∧ out.answer=none ∧ (out.tapes 0).head=1 ∧ NativeSetup out x false := by
  classical
  let cfg:=(nativeProgram tm mode).initialConfig x []
  let out : ProgramConfig (NativeControl Q) 2 (k+4):=
    {state:=.scanRight,tapes:=fun j=>(cfg.tapes j).step
      (if j=0 then .extra 0 else (cfg.tapes j).read (cfg.tapes j).head)
      (if j=0 then .right else .stay),answer:=none}
  have hstep : (nativeProgram tm mode).run A x [] 1=out := by
    rfl
  rw [hstep]
  refine ⟨rfl,rfl,?_,?_⟩
  · simp [out,cfg,native_initial_input,Tape.step,Tape.input]
  · constructor
    · change ((cfg.tapes 0).step (.extra 0) .right).read 0=.extra 0
      have hh : (cfg.tapes 0).head=0 := by simp [cfg,native_initial_input,Tape.input]
      rw [←hh,tape_step_read_self]
    · change ((cfg.tapes 0).step (.extra 0) .right).read ((x.length:ℤ)+1)=.blank
      rw [tape_step_read_ne]
      · rw [show cfg.tapes 0=Tape.input x from native_initial_input tm mode x]
        simpa only [tape_input_read,dif_neg (show ¬x.length<x.length by omega)] using
          (show (Tape.input x : Tape 2).read ((x.length:ℤ)+1)=.blank from by simp [tape_input_read])
      · simp [cfg,native_initial_input,Tape.input]
        omega
    · intro i hi
      change ((cfg.tapes 0).step (.extra 0) .right).read ((i:ℤ)+1)=.bit x[i]
      rw [tape_step_read_ne]
      · rw [show cfg.tapes 0=Tape.input x from native_initial_input tm mode x]
        simpa only [tape_input_read,dif_pos hi] using (tape_input_read (a:=2) x i)
      · simp [cfg,native_initial_input,Tape.input]
        omega
    · intro j hj
      change ((cfg.tapes j).step _ _).head=0
      simp only [if_neg hj,Tape.step,add_zero]
      exact (native_initial_other tm mode x j hj).1
    · intro j hj p
      change ((cfg.tapes j).step _ _).read p=.blank
      simp only [if_neg hj,tape_step_same_reads]
      exact (native_initial_other tm mode x j hj).2 p

end APSCounting893.Main
end Component_99

section Component_100
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma finiteProgram_scan_bits {Q : Type} {a k : ℕ} (P : FiniteProgram Q a k) (A : Language)
    (src : Fin k) (loop : Q) (direction : Move)
    (hloop : ∀ (s : Fin k → TapeSymbol a) (b : Bool),s src=.bit b →
      P.transition loop s=.step loop s (fun j=>if j=src then direction else .stay))
    (cfg : ProgramConfig Q a k) (hs : cfg.state=loop) (ha : cfg.answer=none) (n : ℕ)
    (hbits : ∀ i : ℕ,i<n → ∃ b : Bool,(cfg.tapes src).read ((cfg.tapes src).head+(i:ℤ)*moveOffset direction)=.bit b) :
    let out:=P.exec A cfg n
    out.state=loop ∧ out.answer=none ∧
      (out.tapes src).head=(cfg.tapes src).head+(n:ℤ)*moveOffset direction ∧
      (∀ j,j≠src → (out.tapes j).head=(cfg.tapes j).head) ∧
      (∀ j p,(out.tapes j).read p=(cfg.tapes j).read p) := by
  classical
  induction n generalizing cfg with
  | zero => exact ⟨hs,ha,by simp [FiniteProgram.exec],by intro j hj;rfl,by intro j p;rfl⟩
  | succ n ih =>
    obtain ⟨b,hb⟩:=hbits 0 (by omega)
    simp only [Nat.cast_zero,zero_mul,add_zero] at hb
    let cfg1 : ProgramConfig Q a k:=
      {state:=loop,tapes:=fun j=>(cfg.tapes j).step ((cfg.tapes j).read (cfg.tapes j).head)
        (if j=src then direction else .stay),answer:=none}
    have hstep : P.step A cfg=cfg1 := by
      have htr:=hloop (fun j=>(cfg.tapes j).read (cfg.tapes j).head) b hb
      simp [FiniteProgram.step,hs,ha,htr,cfg1]
    have hread1 : ∀ j p,(cfg1.tapes j).read p=(cfg.tapes j).read p := by
      intro j p
      exact tape_step_same_reads _ _ _
    have hhead1 : (cfg1.tapes src).head=(cfg.tapes src).head+moveOffset direction := by
      dsimp only [cfg1]
      simp only [ite_true]
      rfl
    have hbits1 : ∀ i : ℕ,i<n → ∃ b : Bool,(cfg1.tapes src).read
        ((cfg1.tapes src).head+(i:ℤ)*moveOffset direction)=.bit b := by
      intro i hi
      obtain ⟨b,hb⟩:=hbits (i+1) (by omega)
      refine ⟨b,?_⟩
      rw [hread1,hhead1]
      have he : (cfg.tapes src).head+moveOffset direction+(i:ℤ)*moveOffset direction=
          (cfg.tapes src).head+((i+1:ℕ):ℤ)*moveOffset direction := by push_cast;ring
      rw [he]
      exact hb
    have hrec:=ih cfg1 rfl rfl hbits1
    rw [show n+1=1+n by omega,FiniteProgram.exec_add,FiniteProgram.exec_one,hstep]
    refine ⟨hrec.1,hrec.2.1,?_,?_,?_⟩
    · rw [hrec.2.2.1,hhead1]
      push_cast
      ring
    · intro j hj
      rw [hrec.2.2.2.1 j hj]
      simp [cfg1,hj,Tape.step]
    · intro j p
      rw [hrec.2.2.2.2 j p,hread1]

end APSCounting893.Main
end Component_100

section Component_101
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_scan_input_right {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) (cfg : ProgramConfig (NativeControl Q) 2 (k+4))
    (hs : cfg.state=.scanRight) (ha : cfg.answer=none) (hhead : (cfg.tapes 0).head=1)
    (setup : NativeSetup cfg x false) :
    let out:=(nativeProgram tm mode).exec A cfg x.length
    out.state=.scanRight ∧ out.answer=none ∧ (out.tapes 0).head=(x.length:ℤ)+1 ∧ NativeSetup out x false := by
  have hb : ∀ i : ℕ,i<x.length → ∃ b : Bool,(cfg.tapes 0).read
      ((cfg.tapes 0).head+(i:ℤ)*moveOffset .right)=.bit b := by
    intro i hi
    refine ⟨x[i],?_⟩
    simpa only [hhead,moveOffset,mul_one,add_comm] using setup.bits i hi
  have hscan:=finiteProgram_scan_bits (nativeProgram tm mode) A 0 .scanRight .right
    (by intro s b h;simp [nativeProgram,h]) cfg hs ha x.length hb
  refine ⟨hscan.1,hscan.2.1,?_,setup.transport hscan.2.2.2.1 hscan.2.2.2.2⟩
  rw [hscan.2.2.1,hhead]
  simp [moveOffset,add_comm]

lemma native_mark_right {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) (cfg : ProgramConfig (NativeControl Q) 2 (k+4))
    (hs : cfg.state=.scanRight) (ha : cfg.answer=none) (hhead : (cfg.tapes 0).head=(x.length:ℤ)+1)
    (setup : NativeSetup cfg x false) :
    let out:=(nativeProgram tm mode).step A cfg
    out.state=.scanLeft ∧ out.answer=none ∧ (out.tapes 0).head=x.length ∧ NativeSetup out x true := by
  classical
  have hblank : (cfg.tapes 0).read (cfg.tapes 0).head=.blank := by simpa only [hhead,Bool.false_eq_true,if_false] using setup.right
  let out : ProgramConfig (NativeControl Q) 2 (k+4):=
    {state:=.scanLeft,tapes:=fun j=>(cfg.tapes j).step
      (if j=0 then .extra 1 else (cfg.tapes j).read (cfg.tapes j).head)
      (if j=0 then .left else .stay),answer:=none}
  have hstep : (nativeProgram tm mode).step A cfg=out := by simp [FiniteProgram.step,hs,ha,nativeProgram,hblank,out]
  rw [hstep]
  refine ⟨rfl,rfl,?_,?_⟩
  · simp [out,Tape.step,hhead]
  · constructor
    · change ((cfg.tapes 0).step (.extra 1) .left).read 0=.extra 0
      rw [tape_step_read_ne _ _ _ _ (by rw [hhead];omega)]
      exact setup.left
    · change ((cfg.tapes 0).step (.extra 1) .left).read ((x.length:ℤ)+1)=.extra 1
      rw [←hhead,tape_step_read_self]
    · intro i hi
      change ((cfg.tapes 0).step (.extra 1) .left).read ((i:ℤ)+1)=.bit x[i]
      rw [tape_step_read_ne _ _ _ _ (by rw [hhead];omega)]
      exact setup.bits i hi
    · intro j hj
      change ((cfg.tapes j).step _ _).head=0
      simpa only [if_neg hj,tape_step_head_stay] using setup.otherHead j hj
    · intro j hj p
      change ((cfg.tapes j).step _ _).read p=.blank
      simp only [if_neg hj,tape_step_same_reads]
      exact setup.otherRead j hj p

end APSCounting893.Main
end Component_101

section Component_102
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def nativeWorkWrite (old : TapeSymbol 2) : Option (Option Bool) → TapeSymbol 2
  | none=>old
  | some b=>nativeSymbol b

lemma nativeWorkTape_step (t : Tape 2) (contents : ℤ → Option Bool) (pos : ℤ)
    (hhead : t.head=pos) (hread : ∀ i,t.read i=nativeSymbol (contents i))
    (write : Option (Option Bool)) (move : SignType) :
    let t':=t.step (nativeWorkWrite (t.read t.head) write) (nativeMove move)
    t'.head=pos+(move.cast:ℤ) ∧
      ∀ i,t'.read i=nativeSymbol ((match write with | none=>contents | some b=>Function.update contents pos b) i) := by
  constructor
  · change t.head+moveOffset (nativeMove move)=_
    rw [nativeMove_offset,hhead]
  · intro i
    cases write with
    | none => simpa only [nativeWorkWrite,tape_step_same_reads] using hread i
    | some b =>
      change (t.step (nativeSymbol b) (nativeMove move)).read i=nativeSymbol (Function.update contents pos b i)
      by_cases hi : i=pos
      · subst i
        rw [←hhead,tape_step_read_self]
        simp
      · rw [tape_step_read_ne t _ _ i (by rwa [hhead]),Function.update_of_ne hi]
        exact hread i

lemma native_output_last (word : Word) (output : Option Bool) :
    (word++output.toList).getLastD false=output.getD (word.getLastD false) := by
  cases output <;> simp

end APSCounting893.Main
end Component_102

section Component_103
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_tape_value {k : ℕ} (i : ℕ) (hi : i<4) : (Fin.ofNat (k+4) i).val=i := by
  exact Nat.mod_eq_of_lt (by omega)

lemma nativeWrites_work {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) (j : Fin k) :
    nativeWrites act s (nativeWorkTape j)=nativeWorkWrite (s (nativeWorkTape j)) (act.workTapes j).1 := by
  unfold nativeWrites
  have hv : 4≤(nativeWorkTape j).val := by dsimp [nativeWorkTape];omega
  rw [dif_pos hv]
  have he : (⟨(nativeWorkTape j).val-4,by have hh:=(nativeWorkTape j).isLt;omega⟩:Fin k)=j := by
    apply Fin.ext
    simp [nativeWorkTape]
  rw [he]
  rfl

lemma nativeMoves_work {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) (j : Fin k) :
    nativeMoves act s (nativeWorkTape j)=nativeMove (act.workTapes j).2 := by
  unfold nativeMoves
  have hv : 4≤(nativeWorkTape j).val := by dsimp [nativeWorkTape];omega
  rw [dif_pos hv]
  congr 2

lemma nativeWrites_input {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) : nativeWrites act s 0=s 0 := by
  have h03 : (0:Fin (k+4))≠3 := by
    intro h
    have hh:=congrArg Fin.val h
    change 0%(k+4)=3%(k+4) at hh
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh
    omega
  simp [nativeWrites,h03]

lemma nativeMoves_input {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) : nativeMoves act s 0=nativeInputMove (s 0) act.inputTape := by
  simp [nativeMoves]

lemma nativeWrites_output {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) : nativeWrites act s 3=act.output.elim (s 3) TapeSymbol.bit := by
  have hv : (3:Fin (k+4)).val=3 := native_tape_value 3 (by decide)
  simp only [nativeWrites,hv,show ¬4≤3 by omega,dite_false,ite_true]
  cases act.output <;> rfl

lemma nativeMoves_output {Q : Type} {k : ℕ} (act : Turing.Action k Bool Q)
    (s : Fin (k+4) → TapeSymbol 2) : nativeMoves act s 3=if act.output.isSome then .right else .stay := by
  have hv : (3:Fin (k+4)).val=3 := native_tape_value 3 (by decide)
  have h30 : (3:Fin (k+4))≠0 := by
    intro h
    have hh:=congrArg Fin.val h
    change 3%(k+4)=0%(k+4) at hh
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh
    omega
  simp [nativeMoves,Nat.mod_eq_of_lt (show 3<k+4 by omega),h30]

end APSCounting893.Main
end Component_103

section Component_104
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_scan_input_left {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) (cfg : ProgramConfig (NativeControl Q) 2 (k+4))
    (hs : cfg.state=.scanLeft) (ha : cfg.answer=none) (hhead : (cfg.tapes 0).head=x.length)
    (setup : NativeSetup cfg x true) :
    let out:=(nativeProgram tm mode).exec A cfg x.length
    out.state=.scanLeft ∧ out.answer=none ∧ (out.tapes 0).head=0 ∧ NativeSetup out x true := by
  have hb : ∀ i : ℕ,i<x.length → ∃ b : Bool,(cfg.tapes 0).read
      ((cfg.tapes 0).head+(i:ℤ)*moveOffset .left)=.bit b := by
    intro i hi
    let j:=x.length-(i+1)
    have hj : j<x.length := by dsimp [j];omega
    refine ⟨x[j],?_⟩
    rw [hhead]
    have he : (x.length:ℤ)+(i:ℤ)*moveOffset .left=(j:ℤ)+1 := by dsimp [j,moveOffset];omega
    rw [he]
    exact setup.bits j hj
  have hscan:=finiteProgram_scan_bits (nativeProgram tm mode) A 0 .scanLeft .left
    (by intro s b h;simp [nativeProgram,h]) cfg hs ha x.length hb
  refine ⟨hscan.1,hscan.2.1,?_,setup.transport hscan.2.2.2.1 hscan.2.2.2.2⟩
  rw [hscan.2.2.1,hhead]
  simp [moveOffset]

lemma native_finish_setup {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) (cfg : ProgramConfig (NativeControl Q) 2 (k+4))
    (hs : cfg.state=.scanLeft) (ha : cfg.answer=none) (hhead : (cfg.tapes 0).head=0)
    (setup : NativeSetup cfg x true) :
    NativeRepresentation ((nativeProgram tm mode).step A cfg) (Turing.Cfg.init tm.q₀ x) := by
  classical
  have hmark : (cfg.tapes 0).read (cfg.tapes 0).head=.extra 0 := by rw [hhead];exact setup.left
  let out : ProgramConfig (NativeControl Q) 2 (k+4):=
    {state:=.simulate (some tm.q₀) false,tapes:=fun j=>(cfg.tapes j).step ((cfg.tapes j).read (cfg.tapes j).head)
      (if j=0 ∨ j=3 then .right else .stay),answer:=none}
  have hstep : (nativeProgram tm mode).step A cfg=out := by simp [FiniteProgram.step,hs,ha,nativeProgram,hmark,out]
  rw [hstep]
  constructor
  · rfl
  · rfl
  · constructor
    · simp [out,Tape.step,hhead,Turing.Cfg.init,Nat.mod_eq_of_lt (show 1<x.length+2 by omega)]
    · change ((cfg.tapes 0).step _ _).read 0=.extra 0
      rw [tape_step_same_reads]
      exact setup.left
    · change ((cfg.tapes 0).step _ _).read ((x.length:ℤ)+1)=.extra 1
      rw [tape_step_same_reads]
      exact setup.right
    · intro i hi
      change ((cfg.tapes 0).step _ _).read ((i:ℤ)+1)=.bit x[i]
      rw [tape_step_same_reads]
      exact setup.bits i hi
  · intro j
    have h0:=nativeWorkTape_ne_small j 0 (by decide)
    have h3:=nativeWorkTape_ne_small j 3 (by decide)
    change ((cfg.tapes (nativeWorkTape j)).step _ _).head=0
    have hn : ¬(nativeWorkTape j=0 ∨ nativeWorkTape j=3) := by
      rintro (h|h)
      · exact h0 h
      · exact h3 h
    rw [if_neg hn,tape_step_head_stay]
    exact setup.otherHead _ h0
  · intro j p
    have h0:=nativeWorkTape_ne_small j 0 (by decide)
    change ((cfg.tapes (nativeWorkTape j)).step _ _).read p=.blank
    rw [tape_step_same_reads]
    exact setup.otherRead _ h0 p
  · have h30 : (3:Fin (k+4))≠0 := by
      intro h
      have hh:=congrArg Fin.val h
      change 3%(k+4)=0%(k+4) at hh
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh
      omega
    simpa [out,Turing.Cfg.init] using
      native_blank_tape_start _ (setup.otherHead 3 h30) (setup.otherRead 3 h30)

end APSCounting893.Main
end Component_104

section Component_105
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma nativeProgram_preprocessing {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) :
    NativeRepresentation ((nativeProgram tm mode).run A x [] (2*x.length+3)) (Turing.Cfg.init tm.q₀ x) := by
  let P:=nativeProgram tm mode
  let p1:=P.run A x [] 1
  let p2:=P.exec A p1 x.length
  let p3:=P.step A p2
  let p4:=P.exec A p3 x.length
  let p5:=P.step A p4
  have h1:=native_mark_left tm mode A x
  have h2:=native_scan_input_right tm mode A x p1 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  have h3:=native_mark_right tm mode A x p2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
  have h4:=native_scan_input_left tm mode A x p3 h3.1 h3.2.1 h3.2.2.1 h3.2.2.2
  have h5 : NativeRepresentation p5 (Turing.Cfg.init tm.q₀ x):=
    native_finish_setup tm mode A x p4 h4.1 h4.2.1 h4.2.2.1 h4.2.2.2
  have hrun : P.run A x [] (2*x.length+3)=p5 := by
    rw [show 2*x.length+3=1+(x.length+(1+(x.length+1))) by omega]
    change P.exec A (P.initialConfig x []) (1+(x.length+(1+(x.length+1))))=p5
    rw [FiniteProgram.exec_add]
    change P.exec A p1 (x.length+(1+(x.length+1)))=p5
    rw [FiniteProgram.exec_add]
    change P.exec A p2 (1+(x.length+1))=p5
    rw [FiniteProgram.exec_add,FiniteProgram.exec_one]
    change P.exec A p3 (x.length+1)=p5
    rw [FiniteProgram.exec_add,FiniteProgram.exec_one]
  rw [hrun]
  exact h5

end APSCounting893.Main
end Component_105

section Component_106
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma NativeInputTape.read_head {k : ℕ} {Q : Type} {x : Word} {t : Tape 2}
    {cfg : Turing.Cfg k Bool Q x} (h : NativeInputTape t cfg) :
    readNativeSymbol (t.read t.head)=cfg.inputSymbol := by
  by_cases hp0 : cfg.inputPos.val=0
  · rw [h.head,hp0]
    simp only [Nat.cast_zero,h.left]
    rw [Turing.inputSymbol_eq_none_of_boundary (Or.inl hp0)]
    rfl
  · by_cases hpend : cfg.inputPos.val=x.length+1
    · rw [h.head,hpend]
      simp only [Nat.cast_add,Nat.cast_one,h.right]
      rw [Turing.inputSymbol_eq_none_of_boundary (Or.inr hpend)]
      rfl
    · have hi : cfg.inputPos.val-1<x.length := by have hh:=cfg.inputPos.isLt;omega
      have hpos : cfg.inputPos.val=1+(cfg.inputPos.val-1) := by omega
      have hh:=h.bits (cfg.inputPos.val-1) hi
      rw [h.head]
      have ht : (cfg.inputPos.val:ℤ)=((cfg.inputPos.val-1:ℕ):ℤ)+1 := by omega
      rw [ht,hh,Turing.inputSymbolInner (cfg.inputPos.val-1) hpos hi]
      rfl

lemma NativeInputTape.move_head {k : ℕ} {Q : Type} {x : Word} {t : Tape 2}
    {cfg : Turing.Cfg k Bool Q x} (h : NativeInputTape t cfg) (m : SignType) :
    t.head+moveOffset (nativeInputMove (t.read t.head) m)=
      ((Turing.moveInputPos cfg.inputPos m).val:ℤ) := by
  have hv:=Turing.val_moveInputPos_eq cfg.inputPos m
  by_cases hp0 : cfg.inputPos.val=0
  · rw [h.head,hp0]
    simp only [Nat.cast_zero,h.left]
    cases m <;> simp [nativeInputMove,moveOffset,Turing.moveInputPos,SignType.cast] at hv ⊢ <;> omega
  · by_cases hpend : cfg.inputPos.val=x.length+1
    · rw [h.head,hpend]
      simp only [Nat.cast_add,Nat.cast_one,h.right]
      cases m <;> simp [nativeInputMove,moveOffset,SignType.cast] at hv ⊢ <;> omega
    · have hi : cfg.inputPos.val-1<x.length := by have hh:=cfg.inputPos.isLt;omega
      have hh:=h.bits (cfg.inputPos.val-1) hi
      have ht : (cfg.inputPos.val:ℤ)=((cfg.inputPos.val-1:ℕ):ℤ)+1 := by omega
      rw [h.head,ht,hh]
      cases m <;> simp [nativeInputMove,moveOffset,SignType.cast] at hv ⊢ <;> omega

lemma NativeInputTape.step {k : ℕ} {Q : Type} {x : Word} {t : Tape 2}
    {cfg : Turing.Cfg k Bool Q x} (h : NativeInputTape t cfg) (act : Turing.Action k Bool Q) :
    NativeInputTape (t.step (t.read t.head) (nativeInputMove (t.read t.head) act.inputTape)) (act.apply cfg) := by
  constructor
  · change t.head+moveOffset (nativeInputMove (t.read t.head) act.inputTape)=_
    exact h.move_head act.inputTape
  · rw [tape_step_same_reads];exact h.left
  · rw [tape_step_same_reads];exact h.right
  · intro i hi
    rw [tape_step_same_reads]
    exact h.bits i hi

end APSCounting893.Main
end Component_106

section Component_107
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def nativeStepConfig {Q : Type} {k : ℕ} (pc : ProgramConfig (NativeControl Q) 2 (k+4))
    (act : Turing.Action k Bool Q) (last : Bool) : ProgramConfig (NativeControl Q) 2 (k+4):=
  let s:=fun j=>(pc.tapes j).read (pc.tapes j).head
  {state:=.simulate act.state (act.output.getD last),
    tapes:=fun j=>(pc.tapes j).step (nativeWrites act s j) (nativeMoves act s j),answer:=none}

lemma nativeProgram_live_step {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) {x : Word} (pc : ProgramConfig (NativeControl Q) 2 (k+4))
    (cfg : Turing.Cfg k Bool Q x) (rep : NativeRepresentation pc cfg) (q : Q) (hq : cfg.state=some q) :
    (nativeProgram tm mode).step A pc=
      nativeStepConfig pc (tm.tr q cfg.inputSymbol cfg.workTapeSymbols) (cfg.output.getLastD false) := by
  classical
  have hinput:=rep.input.read_head
  have hwork : (fun j=>readNativeSymbol ((pc.tapes (nativeWorkTape j)).read (pc.tapes (nativeWorkTape j)).head))=
      cfg.workTapeSymbols := by
    funext j
    rw [rep.workHead j,rep.workRead j]
    simp only [read_nativeSymbol,Turing.Cfg.workTapeSymbols]
  simp only [FiniteProgram.step,rep.answer,Option.isSome_none,Bool.false_eq_true,if_false,nativeProgram,
    rep.state,hq]
  rw [hinput,hwork]
  rfl

lemma nativeRepresentation_live_step {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) {x : Word} (pc : ProgramConfig (NativeControl Q) 2 (k+4))
    (cfg : Turing.Cfg k Bool Q x) (rep : NativeRepresentation pc cfg) (q : Q) (hq : cfg.state=some q) :
    NativeRepresentation ((nativeProgram tm mode).step A pc) (tm.step cfg) := by
  rw [nativeProgram_live_step tm mode A pc cfg rep q hq,tm.step_of_state hq]
  let act:=tm.tr q cfg.inputSymbol cfg.workTapeSymbols
  change NativeRepresentation (nativeStepConfig pc act (cfg.output.getLastD false)) (act.apply cfg)
  constructor
  · simp only [nativeStepConfig,Turing.Action.apply,native_output_last]
  · rfl
  · change NativeInputTape ((pc.tapes 0).step _ _) (act.apply cfg)
    simp only [nativeWrites_input,nativeMoves_input]
    exact rep.input.step act
  · intro j
    change ((pc.tapes (nativeWorkTape j)).step _ _).head=_
    simp only [nativeWrites_work,nativeMoves_work]
    exact (nativeWorkTape_step _ _ _ (rep.workHead j) (rep.workRead j) (act.workTapes j).1 (act.workTapes j).2).1
  · intro j p
    change ((pc.tapes (nativeWorkTape j)).step _ _).read p=_
    simp only [nativeWrites_work,nativeMoves_work]
    have hh:=(nativeWorkTape_step _ _ _ (rep.workHead j) (rep.workRead j) (act.workTapes j).1 (act.workTapes j).2).2 p
    cases hw : (act.workTapes j).1 with
    | none => simpa [Turing.Action.apply,hw,nativeWorkWrite] using hh
    | some b =>
      by_cases hp : p=cfg.workTapePos j <;>
        simpa [Turing.Action.apply,hw,nativeWorkWrite,Function.update,hp] using hh
  · change TapePrefix ((pc.tapes 3).step _ _) (cfg.output++act.output.toList)
    simp only [nativeWrites_output,nativeMoves_output]
    cases ho : act.output with
    | none => simpa [ho] using rep.output.stay
    | some b => simpa [ho] using rep.output.append b

end APSCounting893.Main
end Component_107

section Component_108
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma nativeProgram_simulate_to_halt {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x : Word) (tau : ℕ) (hhalt : tm.HaltsAt (tm.initCfg x) tau) :
    ∀ u : ℕ,u≤tau → NativeRepresentation
      ((nativeProgram tm mode).run A x [] (2*x.length+3+u)) (tm.runFrom (tm.initCfg x) u) := by
  intro u
  induction u with
  | zero =>
    intro hu
    simpa [Turing.MultiTapeTM.runFrom,Turing.MultiTapeNTM.initCfg] using nativeProgram_preprocessing tm mode A x
  | succ u ih =>
    intro hu
    have rep:=ih (by omega)
    have hnot:=hhalt.not_halted (show u<tau by omega)
    cases hq : (tm.runFrom (tm.initCfg x) u).state with
    | none => exact False.elim (hnot hq)
    | some q =>
      rw [show 2*x.length+3+(u+1)=(2*x.length+3+u)+1 by omega,FiniteProgram.run_succ,Turing.MultiTapeTM.runFrom_succ]
      exact nativeRepresentation_live_step tm mode A _ _ rep q hq

lemma nativeProgram_finish {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) {x : Word} (pc : ProgramConfig (NativeControl Q) 2 (k+4))
    (cfg : Turing.Cfg k Bool Q x) (rep : NativeRepresentation pc cfg) (hn : cfg.state=none) :
    ((nativeProgram tm mode).step A pc).answer=some (if mode then cfg.output.getLastD false else true) ∧
      (((nativeProgram tm mode).step A pc).tapes 3).word=cfg.output := by
  have hstep : (nativeProgram tm mode).step A pc=
      {pc with answer:=some (if mode then cfg.output.getLastD false else true)} := by
    simp [FiniteProgram.step,rep.answer,rep.state,hn,nativeProgram]
  rw [hstep]
  exact ⟨rfl,rep.output.word⟩

lemma native_first_halt_output {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q)
    (x output : Word) (T S : ℕ) (h : tm.ComputesInTimeAndSpace x output T S) :
    ∃ tau≤T,tm.HaltsAt (tm.initCfg x) tau ∧ (tm.runFrom (tm.initCfg x) tau).output=output := by
  obtain ⟨tau,htau,hhalt⟩:=Turing.MultiTapeTM.exists_haltsAt (Turing.MultiTapeTM.runsInTime_iff_halted.mp h.2.1)
  obtain ⟨u,hu,houtput⟩:=h.1
  have heq : tm.runFrom (tm.initCfg x) tau=tm.runFrom (tm.initCfg x) u := by
    rcases le_total tau u with htu|hut
    · exact (hhalt.runFrom_eq htu).symm
    · exact tm.runFrom_eq_of_halt _ hut hu
  refine ⟨tau,htau,hhalt,?_⟩
  rw [heq]
  exact houtput

end APSCounting893.Main
end Component_108

section Component_109
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma nativeProgram_computation {Q : Type} {k : ℕ} (tm : Turing.MultiTapeTM k Bool Q) (mode : Bool)
    (A : Language) (x output : Word) (T S : ℕ) (h : tm.ComputesInTimeAndSpace x output T S) :
    ∃ tau≤T,
      ((nativeProgram tm mode).run A x [] (2*x.length+3+tau+1)).answer=
        some (if mode then output.getLastD false else true) ∧
      (((nativeProgram tm mode).run A x [] (2*x.length+3+tau+1)).tapes 3).word=output := by
  obtain ⟨tau,htau,hhalt,houtput⟩:=native_first_halt_output tm x output T S h
  have rep:=nativeProgram_simulate_to_halt tm mode A x tau hhalt tau (le_refl tau)
  have hfinish:=nativeProgram_finish tm mode A _ _ rep hhalt.halted
  rw [houtput] at hfinish
  refine ⟨tau,htau,?_⟩
  rw [FiniteProgram.run_succ]
  exact hfinish

end APSCounting893.Main
end Component_109

section Component_110
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_simulation_clock (c d n tau : ℕ) (h : tau≤c*(n+1)^d) :
    2*n+3+tau+1≤polyBound (c+4) (d+1) n := by
  have hp : (n+1)^d≤(n+1)^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n+1≤(n+1)^(d+1) := by
    calc
      n+1=(n+1)^1 := by simp
      _≤(n+1)^(d+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have ht : tau≤c*(n+1)^(d+1) := h.trans (Nat.mul_le_mul_left c hp)
  unfold polyBound
  nlinarith

lemma native_polynomial_machine (f : Word → Word)
    (h : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (mode : Bool) (A : Language) :
    ∃ (M : OracleMachine) (c d : ℕ),∀ x : Word,
      (machineRun M A x [] (polyBound c d x.length)).answer=
        some (if mode then (f x).getLastD false else true) ∧
      ((machineRun M A x [] (polyBound c d x.length)).tapes M.outputTape).word=f x := by
  classical
  obtain ⟨time,space,htime,hspace,k,Q,hQ,tm,hm⟩:=h
  letI : Finite Q:=hQ
  letI : Fintype Q:=Fintype.ofFinite Q
  obtain ⟨c,d,hbound⟩:=Cslib.polynomiallyBounded_iff_le.mp htime
  let P:=nativeProgram tm mode
  refine ⟨P.compile,c+4,d+1,?_⟩
  intro x
  have hx : tm.ComputesInTimeAndSpace x (f x) (time x.length) (space x.length) := by
    simpa only [Turing.MultiTapeTM.encBits,Function.Embedding.refl_apply] using hm x
  obtain ⟨tau,htau,hanswer,hword⟩:=nativeProgram_computation tm mode A x (f x) (time x.length) (space x.length) hx
  have ha : (machineRun P.compile A x [] (2*x.length+3+tau+1)).answer=
      some (if mode then (f x).getLastD false else true) := by
    rw [FiniteProgram.compile_run]
    exact hanswer
  have hw : ((machineRun P.compile A x [] (2*x.length+3+tau+1)).tapes P.compile.outputTape).word=f x := by
    rw [FiniteProgram.compile_run]
    exact hword
  have hT : 2*x.length+3+tau+1≤polyBound (c+4) (d+1) x.length :=
    native_simulation_clock c d x.length tau (htau.trans (hbound x.length))
  have his : (machineRun P.compile A x [] (2*x.length+3+tau+1)).answer.isSome := by rw [ha];rfl
  have hpersist:=machineRun_halted_persistent P.compile A x [] (2*x.length+3+tau+1)
    (polyBound (c+4) (d+1) x.length-(2*x.length+3+tau+1)) his
  rw [Nat.add_sub_of_le hT] at hpersist
  rw [hpersist]
  exact ⟨ha,hw⟩

lemma native_polynomial_function (f : Word → Word)
    (h : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (A : Language) : FunctionInPWithOracle A f := by
  obtain ⟨M,c,d,hm⟩:=native_polynomial_machine f h false A
  refine ⟨M,c,d,?_⟩
  intro x
  have hh:=hm x
  exact ⟨by rw [hh.1];rfl,hh.2⟩

lemma native_polynomial_predicate (f : Word → Bool)
    (h : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBool)
    (A : Language) : InOracleP A (fun x=>f x=true) := by
  have hword : Turing.MultiTapeTM.ComputableInPolyTime (fun x=>[f x])
      Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits := by
    obtain ⟨time,space,htime,hspace,k,Q,hQ,tm,hm⟩:=h
    refine ⟨time,space,htime,hspace,k,Q,hQ,tm,?_⟩
    intro x
    simpa only [Turing.MultiTapeTM.encBool_apply,Turing.MultiTapeTM.encBits,Function.Embedding.refl_apply] using hm x
  obtain ⟨M,c,d,hm⟩:=native_polynomial_machine (fun x=>[f x]) hword true A
  refine ⟨M,c,d,?_⟩
  intro x
  refine ⟨f x,?_,Iff.rfl⟩
  simpa using (hm x).1

end APSCounting893.Main
end Component_110

section Component_111

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def negateMachine (M : OracleMachine) : OracleMachine :=
  { M with transition := fun q symbols => match M.transition q symbols with
    | .step q write move => .step q write move
    | .query yes no => .query yes no
    | .halt b => .halt (!b) }

def negateConfig (M : OracleMachine) (cfg : MachineConfig M) : MachineConfig (negateMachine M) where
  state := cfg.state
  tapes := cfg.tapes
  answer := cfg.answer.map Bool.not

lemma negateMachine_step (M : OracleMachine) (A : Language) (cfg : MachineConfig M) :
    machineStep (negateMachine M) A (negateConfig M cfg) = negateConfig M (machineStep M A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : M.transition q (fun j => (tapes j).read (tapes j).head) with
      | step q' write move => simp [machineStep, negateMachine, negateConfig, h]
      | query yes no => simp [machineStep, negateMachine, negateConfig, h]
      | halt b => simp [machineStep, negateMachine, negateConfig, h]

lemma negateMachine_initial (M : OracleMachine) (x w : Word) :
    initialConfig (negateMachine M) x w = negateConfig M (initialConfig M x w) := rfl

lemma negateMachine_run (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun (negateMachine M) A x w t = negateConfig M (machineRun M A x w t) := by
  induction t with
  | zero => exact negateMachine_initial M x w
  | succ t ih =>
      rw [machineRun_succ, machineRun_succ, ih, negateMachine_step]

lemma InOracleP.compl {A L : Language} (hL : InOracleP A L) : InOracleP A (fun x => ¬ L x) := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨negateMachine M, c, d, ?_⟩
  intro x
  obtain ⟨b, hb, hbx⟩ := hM x
  refine ⟨!b, ?_, ?_⟩
  · rw [negateMachine_run]
    change (machineRun M A x [] (polyBound c d x.length)).answer.map Bool.not = some (!b)
    rw [hb]
    rfl
  · cases b <;> simp_all

lemma InOracleP.inOraclePP {A L : Language} (hL : InOracleP A L) : InOraclePP A L := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨M, c, d, 0, 0, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa [polyBound] using hw)
    subst w
    obtain ⟨b, hb, _⟩ := hM x
    rw [hb]
    rfl
  · intro x
    obtain ⟨b, hb, hbx⟩ := hM x
    have hset : {w : Word | w.length = polyBound 0 0 x.length ∧
        (machineRun M A x w (polyBound c d x.length)).answer = some true} =
        if b then {[]} else ∅ := by
      ext w
      simp only [polyBound, zero_mul, List.length_eq_zero_iff, Set.mem_setOf_eq]
      by_cases hw : w = []
      · subst w
        dsimp [polyBound] at hb
        cases b <;> simp [hb]
      · simp [hw]
    rw [hset]
    cases b <;> simp_all [polyBound]

end APSCounting893.Main
end Component_111

section Component_112
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma native_oracle_preimage (f : Word → Word)
    (h : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (A : Language) : InOracleP A (fun x => A (f x)) := by
  classical
  obtain ⟨time,space,htime,hspace,k,Q,hQ,tm,hm⟩ := h
  letI : Finite Q := hQ
  letI : Fintype Q := Fintype.ofFinite Q
  obtain ⟨c,d,hbound⟩ := Cslib.polynomiallyBounded_iff_le.mp htime
  let P := nativeProgram tm false
  let W := outputOracleProgram P
  refine ⟨W.compile,c+5,d+1,?_⟩
  intro x
  have hx : tm.ComputesInTimeAndSpace x (f x) (time x.length) (space x.length) := by
    simpa only [Turing.MultiTapeTM.encBits,Function.Embedding.refl_apply] using hm x
  obtain ⟨tau,htau,hanswer,hword⟩ :=
    nativeProgram_computation tm false (fun _ => False) x (f x) (time x.length) (space x.length) hx
  let start := 2*x.length+3+tau+1
  let T := polyBound (c+4) (d+1) x.length
  have hstart : start ≤ T := native_simulation_clock c d x.length tau (htau.trans (hbound x.length))
  have hanswer' : (P.run (fun _ => False) x [] start).answer=some true := hanswer
  have his : (P.run (fun _ => False) x [] start).answer.isSome := by rw [hanswer'];rfl
  have hpersist := finiteProgram_run_halted P (fun _ => False) x [] start (T-start) his
  rw [Nat.add_sub_of_le hstart] at hpersist
  have hT : (P.run (fun _ => False) x [] T).answer.isSome := by rw [hpersist];exact his
  have hw : ((P.run (fun _ => False) x [] T).tapes P.outputTape).word=f x := by
    rw [hpersist]
    exact hword
  have hquery := outputOracleProgram_computation P (nativeProgram_query_unused tm false) A x T hT
  rw [hw] at hquery
  have hclock : T+1 ≤ polyBound (c+5) (d+1) x.length := by
    have hv : 1 ≤ (x.length+1)^(d+1) := Nat.one_le_pow _ _ (by omega)
    dsimp [T,polyBound]
    nlinarith
  have hhalt : (W.run A x [] (T+1)).answer.isSome := by rw [hquery];rfl
  have hwp := finiteProgram_run_halted W A x [] (T+1)
    (polyBound (c+5) (d+1) x.length-(T+1)) hhalt
  rw [Nat.add_sub_of_le hclock] at hwp
  refine ⟨decide (A (f x)),?_,by simp⟩
  rw [FiniteProgram.compile_run,hwp]
  exact hquery

lemma AtCHLevel.native_preimage {A : Language} {j : ℕ} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    AtCHLevel (j+1) (fun x => A (f x)) :=
  ⟨A,hA,(native_oracle_preimage f hf A).inOraclePP⟩

end APSCounting893.Main
end Component_112

section Component_113
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_parametric_prime_query (base : Word → ℕ)
    (hBase : ComputableTidilyInPolyTime base encBits encNat) :
    ∃ query : Word → Word,ComputableTidilyInPolyTime query encBits encBits ∧
      ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
        (n : ℕ) (C : ArithmeticCircuit n),
        query ([false]++(CoefficientPresentation.finite p hp f hf).encode++C.encode)=
          pairWord (frame (C.encode++encodeList encodeInt [])++(base C.encode).bits)
            (encodeNat p++encodeList encodeNat ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val))) := by
  let query : Word → Word := fun x =>
    let data := finiteCircuitInputData x
    pairWord (frame (data.2.2++encodeList encodeInt [])++(base data.2.2).bits)
      (encodeNat data.1++encodeList encodeNat data.2.1)
  have hC := native_finite_circuit_input_data.snd'.snd'
  have hSample := bitsAppend
    ((bitsFrame encBits).comp (bitsAppend hC (const (encodeList encodeInt ([] : List ℤ)))))
    ((natBits).comp (hBase.comp hC))
  have hField := bitsAppend (native_encodeNat.comp native_finite_circuit_input_data.fst')
    ((native_encodeList encNat encodeNat native_encodeNat).comp native_finite_circuit_input_data.snd'.fst')
  have hQuery : ComputableTidilyInPolyTime query encBits encBits :=
    bitsAppend ((bitsFrame encBits).comp hSample) hField
  refine ⟨query,hQuery,?_⟩
  intro p hp f hf n C
  simp only [query,finite_circuit_input_data_typed]
end APSCounting893.Main
end Component_113

section Component_114
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Turing.MultiTapeTM
lemma uniform_parametric_prime_circuit_aps_in_ch_proof :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) (hp : p.Prime) (r : ℕ) (C : ArithmeticCircuit (r+1))
        (hOutput : C.outputs.length=r+1),
        ValidCircuit (primeCoefficientPresentation p hp) C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) → 0<r →
        let K := (primeCoefficientPresentation p hp).Field
        let E := FractionRing (Polynomial K)
        let F := fun j : Fin (r+1) => finitePolynomialCoefficientEquiv K r
          (circuitPolynomials (primeCoefficientPresentation p hp) C (Fin.cast hOutput.symm j))
        RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map (algebraMap E (AlgebraicClosure E))
          (MvPolynomial.map (algebraMap (Polynomial K) E) (F j))))=((r : ℕ∞) : WithBot ℕ∞) →
        (L ([false]++(primeCoefficientPresentation p hp).encode++C.encode) ↔
          (0 : Affine (AlgebraicClosure E) (r+1))∈imageClosure (fun j =>
            MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map (algebraMap (Polynomial K) E) (F j)))) := by
  obtain ⟨A,⟨level,hA⟩,hTest⟩ := parametric_circuit_resultant_trailing_test_in_ch
  obtain ⟨base,hBase,hBaseCode⟩ := native_parametric_normalization_base
  obtain ⟨query,hQuery,hQueryCode⟩ := native_parametric_prime_query base hBase
  refine ⟨fun x => A (query x),⟨level+1,hA.native_preimage query hQuery.computableInPolyTime⟩,?_⟩
  intro p hp r C hOutput hValid hNoDiv hn
  dsimp only
  intro hDim
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hQ,H,hHQ,hHK⟩ := prime_field_division_free_integer_lift p hp C hValid (by
    intro g hg
    cases g with
    | «variable» i => exact True.intro
    | constant cs => exact True.intro
    | add a b => exact True.intro
    | sub a b => exact True.intro
    | mul a b => exact True.intro
    | div a b => exact hNoDiv (.div a b) hg)
  let H' := fun j : Fin (r+1) => H (Fin.cast hOutput.symm j)
  have hH'Q (j : Fin (r+1)) : MvPolynomial.map (Int.castRingHom ℚ) (H' j)=
      circuitPolynomials .rational C (Fin.cast hOutput.symm j) := hHQ _
  have hH'K (j : Fin (r+1)) : MvPolynomial.map (Int.castRingHom (primeCoefficientPresentation p hp).Field) (H' j)=
      circuitPolynomials (primeCoefficientPresentation p hp) C (Fin.cast hOutput.symm j) := hHK _
  have hBaseValue := hBaseCode r C hOutput hQ
  have hB : (2^(C.gates.length+1)+(r+(r+1))+2)*
      (∑ i : Fin (r+(r+1)+1),∏ j∈Finset.univ.erase i,
        Fin.lastCases 2 (fun _ : Fin (r+(r+1)) => 2^(C.gates.length+1)) j)<base C.encode := by
    rw [hBaseValue]
    omega
  have hBPos : 1≤base C.encode := by omega
  have hGeom := parametric_prime_circuit_criterion p hp C hOutput hQ (by
    intro g hg
    cases g with
    | «variable» i => exact True.intro
    | constant cs => exact True.intro
    | add a b => exact True.intro
    | sub a b => exact True.intro
    | mul a b => exact True.intro
    | div a b => exact hNoDiv (.div a b) hg) H' hH'Q hH'K hn (base C.encode) hB hDim
  have hOracle := hTest r C (base C.encode) hOutput hQ (by
    intro g hg
    cases g with
    | «variable» i => exact True.intro
    | constant cs => exact True.intro
    | add a b => exact True.intro
    | sub a b => exact True.intro
    | mul a b => exact True.intro
    | div a b => exact hNoDiv (.div a b) hg) hBPos H' hH'Q p hp (Polynomial.X : Polynomial (ZMod p))
      Polynomial.monic_X (by simp only [Polynomial.natDegree_X];omega)
  change A (query ([false]++(primeCoefficientPresentation p hp).encode++C.encode)) ↔ _
  have hQueryTyped := hQueryCode p hp (Polynomial.X : Polynomial (ZMod p)) Polynomial.irreducible_X (r+1) C
  change query ([false]++(primeCoefficientPresentation p hp).encode++C.encode)=_ at hQueryTyped
  rw [hQueryTyped]
  exact hOracle.trans hGeom.symm
end APSCounting893.Main
end Component_114

open APSCounting893.Main
theorem solution :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (p : ℕ) (hp : p.Prime) (r : ℕ) (C : ArithmeticCircuit (r+1))
        (hOutput : C.outputs.length=r+1),
        ValidCircuit (primeCoefficientPresentation p hp) C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) → 0<r →
        let K := (primeCoefficientPresentation p hp).Field
        let E := FractionRing (Polynomial K)
        let F := fun j : Fin (r+1) => ((MvPolynomial.renameEquiv K (_root_.finSuccEquiv r)).trans (MvPolynomial.optionEquivRight K (Fin r)))
          (circuitPolynomials (primeCoefficientPresentation p hp) C (Fin.cast hOutput.symm j))
        RSCapacity.algDim (imageClosure (fun j => MvPolynomial.map (algebraMap E (AlgebraicClosure E))
          (MvPolynomial.map (algebraMap (Polynomial K) E) (F j))))=((r : ℕ∞) : WithBot ℕ∞) →
        (L ([false]++(primeCoefficientPresentation p hp).encode++C.encode) ↔
          (0 : Affine (AlgebraicClosure E) (r+1))∈imageClosure (fun j =>
            MvPolynomial.map (algebraMap E (AlgebraicClosure E)) (MvPolynomial.map (algebraMap (Polynomial K) E) (F j)))) := by
  exact uniform_parametric_prime_circuit_aps_in_ch_proof

