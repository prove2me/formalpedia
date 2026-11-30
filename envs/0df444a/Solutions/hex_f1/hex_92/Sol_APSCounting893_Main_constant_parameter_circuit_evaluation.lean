-- Prove2me | solution 1 for APSCounting893.Main.constant_parameter_circuit_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:16:11.030937+00:00
-- url     : https://prove2.me/submissions/ea973f68-15f9-4397-a521-bd5a67728c5a

import Definitions.hex_5e.hex_6a.Def_APSCounting893_Main_ConstantParameterCircuitBuilder
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Theorems.hex_9c.hex_5f.Thm_APSCounting893_Main_division_free_circuit_validity_characterization
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma parameterize_constant_no_division {n : ℕ} (labels : List (List ℚ)) (g : ArithmeticGate n) :
    (match g.parameterizeConstant labels with | .div _ _ => False | _ => True) ↔
      (match g with | .div _ _ => False | _ => True) := by
  cases g <;> rfl
lemma parameterize_constant_scalar_valid {n : ℕ} (Q : CoefficientPresentation)
    (labels : List (List ℚ)) (g : ArithmeticGate n) :
    (match g.parameterizeConstant labels with | .constant cs => Q.ValidScalar cs | _ => True) := by
  cases g <;> trivial
lemma parameterize_constant_references {n : ℕ} (labels : List (List ℚ))
    (k : ℕ) (g : ArithmeticGate n) :
    (match g.parameterizeConstant labels with
      | .add a b | .sub a b | .mul a b | .div a b => a < k ∧ b < k | _ => True) ↔
    (match g with
      | .add a b | .sub a b | .mul a b | .div a b => a < k ∧ b < k | _ => True) := by
  cases g <;> rfl
lemma constant_parameter_circuit_validity (P Q : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True) :
    ValidCircuit Q (constantParameterCircuit C) ∧
      (∀ g∈(constantParameterCircuit C).gates,match g with | .div _ _ => False | _ => True) := by
  have hTargetNoDiv : ∀ g∈(constantParameterCircuit C).gates,
      match g with | .div _ _ => False | _ => True := by
    intro g hg
    change g∈C.gates.map (ArithmeticGate.parameterizeConstant C.constantLabels) at hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    have h := hNoDiv g0 hg0
    cases g0 <;> first | trivial | exact h
  refine ⟨?_,hTargetNoDiv⟩
  obtain ⟨hScalars,hReferences,hOutputs⟩ :=
    (division_free_circuit_validity_characterization P C hNoDiv).mp hValid
  apply (division_free_circuit_validity_characterization Q (constantParameterCircuit C) (by
    intro g hg
    have h := hTargetNoDiv g hg
    cases g <;> first | trivial | exact h)).mpr
  refine ⟨?_,?_,?_⟩
  · intro g hg
    change g∈C.gates.map (ArithmeticGate.parameterizeConstant C.constantLabels) at hg
    obtain ⟨g0,hg0,rfl⟩ := List.mem_map.mp hg
    cases g0 <;> trivial
  · intro i
    have hi : i.val < C.gates.length := by simpa using i.isLt
    let j : Fin C.gates.length := ⟨i.val,hi⟩
    have hGate : (constantParameterCircuit C).gates[i]=
        (C.gates[j]).parameterizeConstant C.constantLabels := by
      change (C.gates.map (ArithmeticGate.parameterizeConstant C.constantLabels))[i.val]'(by simpa only [List.length_map] using hi)=
        (C.gates[i.val]'hi).parameterizeConstant C.constantLabels
      rw [List.getElem_map]
    rw [hGate]
    have hRef := hReferences j
    cases hOriginal : C.gates[j] <;>
      simp only [hOriginal,ArithmeticGate.parameterizeConstant] at hRef ⊢ <;>
      first | trivial | exact hRef
  · intro o ho
    simpa using hOutputs o ho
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
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def gateListPolynomials (P : CoefficientPresentation) {n : ℕ}
    (gs : List (ArithmeticGate n)) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  gs.foldl (polynomialCircuitStep P) (some [])
lemma gate_list_append_value {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (g : ArithmeticGate n)
    (values : List (MvPolynomial (Fin n) P.Field)) (v : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values) (hGate : polynomialGateValue P values g=some v) :
    gateListPolynomials P (gs++[g])=some (values++[v]) := by
  simp only [gateListPolynomials,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
  rw [hRun]
  simp [polynomialCircuitStep,hGate]
lemma gate_list_append_mul {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b : ℕ) (x y : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values)
    (ha : values[a]?=some x) (hb : values[b]?=some y) :
    gateListPolynomials P (gs++[.mul a b])=some (values++[x*y]) :=
  gate_list_append_value P gs _ values _ hRun (by simp [polynomialGateValue,ha,hb])
lemma gate_list_append_add {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (a b : ℕ) (x y : MvPolynomial (Fin n) P.Field)
    (hRun : gateListPolynomials P gs=some values)
    (ha : values[a]?=some x) (hb : values[b]?=some y) :
    gateListPolynomials P (gs++[.add a b])=some (values++[x+y]) :=
  gate_list_append_value P gs _ values _ hRun (by simp [polynomialGateValue,ha,hb])
lemma gate_list_append_constant {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (cs : List ℚ) (hRun : gateListPolynomials P gs=some values) :
    gateListPolynomials P (gs++[.constant cs])=some (values++[MvPolynomial.C (P.scalar cs)]) :=
  gate_list_append_value P gs _ values _ hRun rfl
lemma gate_list_append_variable {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (values : List (MvPolynomial (Fin n) P.Field))
    (i : Fin n) (hRun : gateListPolynomials P gs=some values) :
    gateListPolynomials P (gs++[.variable i])=some (values++[MvPolynomial.X i]) :=
  gate_list_append_value P gs _ values _ hRun rfl
lemma prefix_get_some {α : Type} {xs ys : List α} (h : xs <+: ys)
    {i : ℕ} {v : α} (hi : xs[i]?=some v) : ys[i]?=some v := by
  obtain ⟨tail,rfl⟩ := h
  have hBound : i < xs.length := List.getElem?_eq_some_iff.mp hi |>.1
  rw [List.getElem?_append_left hBound]
  exact hi
lemma append_lookup_last {α : Type} (xs : List α) (v : α) :
    (xs++[v])[xs.length]?=some v := by simp
lemma valid_circuit_of_polynomial_run {n : ℕ} (P : CoefficientPresentation)
    (gs : List (ArithmeticGate n)) (outputs : List ℕ)
    (values : List (MvPolynomial (Fin n) P.Field))
    (hRun : gateListPolynomials P gs=some values)
    (hNoDiv : ∀ g∈gs, match g with | .div _ _ => False | _ => True)
    (hScalar : ∀ g∈gs, match g with | .constant cs => P.ValidScalar cs | _ => True)
    (hOutput : ∀ o∈outputs, ∃ v, values[o]?=some v) :
    ValidCircuit P ⟨gs,outputs⟩ := by
  classical
  have hFraction := polynomialCircuitValues_fraction P (⟨gs,outputs⟩ : ArithmeticCircuit n) hNoDiv
  change circuitValues P ⟨gs,outputs⟩=(gateListPolynomials P gs).map _ at hFraction
  rw [hRun,Option.map_some] at hFraction
  refine ⟨hScalar,_,hFraction,?_⟩
  intro o ho
  obtain ⟨v,hv⟩ := hOutput o ho
  exact ⟨_,v,by simpa only [List.getElem?_map,hv,Option.map_some],rfl⟩
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
def ringGateValue {R : Type} [CommRing R] {n : ℕ}
    (vars : Fin n → R) (constants : List ℚ → R) (prior : List R) :
    ArithmeticGate n → Option R
  | .variable i => some (vars i)
  | .constant cs => some (constants cs)
  | .add a b => do return (←prior[a]?)+(←prior[b]?)
  | .sub a b => do return (←prior[a]?)-(←prior[b]?)
  | .mul a b => do return (←prior[a]?)*(←prior[b]?)
  | .div _ _ => none
def ringCircuitStep {R : Type} [CommRing R] {n : ℕ}
    (vars : Fin n → R) (constants : List ℚ → R) (prior : Option (List R))
    (g : ArithmeticGate n) : Option (List R) := do
  let ps ← prior
  let p ← ringGateValue vars constants ps g
  return ps++[p]
def gateListRingValues {R : Type} [CommRing R] {n : ℕ}
    (vars : Fin n → R) (constants : List ℚ → R) (gs : List (ArithmeticGate n)) :
    Option (List R) := gs.foldl (ringCircuitStep vars constants) (some [])
lemma polynomial_gate_value_map {R : Type} [CommRing R] {n : ℕ}
    (P : CoefficientPresentation) (coeff : P.Field →+* R) (vars : Fin n → R)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n) :
    (polynomialGateValue P prior g).map (MvPolynomial.eval₂Hom coeff vars)=
      ringGateValue vars (fun cs => coeff (P.scalar cs))
        (prior.map (MvPolynomial.eval₂Hom coeff vars)) g := by
  cases g with
  | «variable» i => simp [polynomialGateValue,ringGateValue]
  | constant cs => simp [polynomialGateValue,ringGateValue]
  | div a b => rfl
  | add a b | sub a b | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ringGateValue,List.getElem?_map,ha,hb,map_add,map_sub,map_mul]
lemma polynomial_circuit_step_map {R : Type} [CommRing R] {n : ℕ}
    (P : CoefficientPresentation) (coeff : P.Field →+* R) (vars : Fin n → R)
    (prior : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n) :
    (polynomialCircuitStep P prior g).map (List.map (MvPolynomial.eval₂Hom coeff vars))=
      ringCircuitStep vars (fun cs => coeff (P.scalar cs))
        (prior.map (List.map (MvPolynomial.eval₂Hom coeff vars))) g := by
  cases prior with
  | none => rfl
  | some ps =>
    change ((polynomialGateValue P ps g).bind (fun p => some (ps++[p]))).map
      (List.map (MvPolynomial.eval₂Hom coeff vars))=
      (ringGateValue vars (fun cs => coeff (P.scalar cs))
        (ps.map (MvPolynomial.eval₂Hom coeff vars)) g).bind
        (fun p => some (ps.map (MvPolynomial.eval₂Hom coeff vars)++[p]))
    rw [←polynomial_gate_value_map P coeff vars ps g]
    cases h : polynomialGateValue P ps g <;> simp [List.map_append]
lemma polynomial_circuit_fold_map {R : Type} [CommRing R] {n : ℕ}
    (P : CoefficientPresentation) (coeff : P.Field →+* R) (vars : Fin n → R)
    (gs : List (ArithmeticGate n)) (prior : Option (List (MvPolynomial (Fin n) P.Field))) :
    (gs.foldl (polynomialCircuitStep P) prior).map
      (List.map (MvPolynomial.eval₂Hom coeff vars))=
      gs.foldl (ringCircuitStep vars (fun cs => coeff (P.scalar cs)))
        (prior.map (List.map (MvPolynomial.eval₂Hom coeff vars))) := by
  induction gs generalizing prior with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih,polynomial_circuit_step_map]
lemma gate_list_polynomials_map {R : Type} [CommRing R] {n : ℕ}
    (P : CoefficientPresentation) (coeff : P.Field →+* R) (vars : Fin n → R)
    (gs : List (ArithmeticGate n)) :
    (gateListPolynomials P gs).map (List.map (MvPolynomial.eval₂Hom coeff vars))=
      gateListRingValues vars (fun cs => coeff (P.scalar cs)) gs := by
  simpa only [gateListPolynomials,gateListRingValues,Option.map_some,List.map_nil] using
    polynomial_circuit_fold_map P coeff vars gs (some [])
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma constant_parameter_assignment_old {R : Type} {n : ℕ} (labels : List (List ℚ))
    (vars : Fin n → R) (constants : List ℚ → R) (i : Fin n) :
    constantParameterAssignment labels vars constants (Fin.castAdd (labels.length+1) i)=vars i := by
  simp only [constantParameterAssignment,Fin.addCases_left]
lemma constant_parameter_assignment_constant {R : Type} {n : ℕ}
    (labels : List (List ℚ)) (vars : Fin n → R) (constants : List ℚ → R)
    (cs : List ℚ) (hcs : cs∈labels) :
    constantParameterAssignment labels vars constants
      (Fin.natAdd n ⟨labels.idxOf cs,Nat.lt_succ_of_le List.idxOf_le_length⟩)=constants cs := by
  have hIndex : labels.idxOf cs < labels.length := List.idxOf_lt_length_iff.mpr hcs
  simp only [constantParameterAssignment,Fin.addCases_right]
  simp only [List.getElem?_eq_getElem hIndex,List.getElem_idxOf hIndex,Option.getD_some]
lemma constant_label_mem {n : ℕ} (C : ArithmeticCircuit n) (cs : List ℚ)
    (h : ArithmeticGate.constant cs∈C.gates) : cs∈C.constantLabels :=
  List.mem_filterMap.mpr ⟨.constant cs,h,rfl⟩
lemma ring_gate_value_parameterize {R : Type} [CommRing R] {n : ℕ}
    (labels : List (List ℚ)) (vars : Fin n → R) (constants other : List ℚ → R)
    (prior : List R) (g : ArithmeticGate n)
    (hLabels : match g with | .constant cs => cs∈labels | _ => True) :
    ringGateValue (constantParameterAssignment labels vars constants) other prior
      (g.parameterizeConstant labels)=ringGateValue vars constants prior g := by
  cases g with
  | «variable» i =>
    simp only [ArithmeticGate.parameterizeConstant,ringGateValue,constant_parameter_assignment_old]
  | constant cs =>
    simp only [ArithmeticGate.parameterizeConstant,ringGateValue,
      constant_parameter_assignment_constant labels vars constants cs hLabels]
  | add a b | sub a b | mul a b | div a b => rfl
lemma ring_circuit_step_parameterize {R : Type} [CommRing R] {n : ℕ}
    (labels : List (List ℚ)) (vars : Fin n → R) (constants other : List ℚ → R)
    (prior : Option (List R)) (g : ArithmeticGate n)
    (hLabels : match g with | .constant cs => cs∈labels | _ => True) :
    ringCircuitStep (constantParameterAssignment labels vars constants) other prior
      (g.parameterizeConstant labels)=ringCircuitStep vars constants prior g := by
  cases prior with
  | none => rfl
  | some ps =>
    change (ringGateValue (constantParameterAssignment labels vars constants) other ps
      (g.parameterizeConstant labels)).bind (fun v => some (ps++[v]))=
      (ringGateValue vars constants ps g).bind (fun v => some (ps++[v]))
    rw [ring_gate_value_parameterize labels vars constants other ps g hLabels]
lemma ring_circuit_fold_parameterize {R : Type} [CommRing R] {n : ℕ}
    (labels : List (List ℚ)) (vars : Fin n → R) (constants other : List ℚ → R)
    (gs : List (ArithmeticGate n)) (prior : Option (List R))
    (hLabels : ∀ g∈gs,match g with | .constant cs => cs∈labels | _ => True) :
    (gs.map (ArithmeticGate.parameterizeConstant labels)).foldl
      (ringCircuitStep (constantParameterAssignment labels vars constants) other) prior=
      gs.foldl (ringCircuitStep vars constants) prior := by
  induction gs generalizing prior with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [ring_circuit_step_parameterize labels vars constants other prior g (hLabels g (by simp))]
    apply ih
    intro h hh
    exact hLabels h (by simp [hh])
lemma constant_parameter_ring_run {R : Type} [CommRing R] {n : ℕ}
    (C : ArithmeticCircuit n) (vars : Fin n → R) (constants other : List ℚ → R) :
    gateListRingValues (constantParameterAssignment C.constantLabels vars constants) other
      (constantParameterCircuit C).gates=gateListRingValues vars constants C.gates := by
  apply ring_circuit_fold_parameterize
  intro g hg
  cases g with
  | constant cs => exact constant_label_mem C cs hg
  | «variable» i | add a b | sub a b | mul a b | div a b => trivial
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma ring_hom_list_lookup {A R : Type} [CommRing A] [CommRing R] (f : A →+* R)
    (xs : List A) (i : ℕ) : ((xs.map f)[i]?).getD 0=f ((xs[i]?).getD 0) := by
  rw [List.getElem?_map]
  cases h : xs[i]? <;> simp
lemma constant_parameter_circuit_evaluation_proof {R : Type} [CommRing R]
    (P Q : CoefficientPresentation) {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (coeffP : P.Field →+* R) (coeffQ : Q.Field →+* R) (vars : Fin n → R) :
    let assignment := constantParameterAssignment C.constantLabels vars
      (fun cs => coeffP (P.scalar cs))
    ∀ o : Fin C.outputs.length,
      MvPolynomial.eval₂ coeffQ assignment
        (circuitPolynomials Q (constantParameterCircuit C) o)=
      MvPolynomial.eval₂ coeffP vars (circuitPolynomials P C o) := by
  dsimp only
  let assignment := constantParameterAssignment C.constantLabels vars
    (fun cs => coeffP (P.scalar cs))
  obtain ⟨hTargetValid,hTargetNoDiv⟩ := constant_parameter_circuit_validity P Q C hValid hNoDiv
  obtain ⟨source,hSource,hSourceFamily⟩ :=
    polynomialCircuitValues_exists_of_valid_divisionFree P C hValid (by
      intro g hg
      have h := hNoDiv g hg
      cases g <;> first | trivial | exact h)
  obtain ⟨target,hTarget,hTargetFamily⟩ :=
    polynomialCircuitValues_exists_of_valid_divisionFree Q (constantParameterCircuit C) hTargetValid (by
      intro g hg
      have h := hTargetNoDiv g hg
      cases g <;> first | trivial | exact h)
  change gateListPolynomials P C.gates=some source at hSource
  change gateListPolynomials Q (constantParameterCircuit C).gates=some target at hTarget
  have hP := gate_list_polynomials_map P coeffP vars C.gates
  rw [hSource,Option.map_some] at hP
  have hQ := gate_list_polynomials_map Q coeffQ assignment (constantParameterCircuit C).gates
  rw [hTarget,Option.map_some] at hQ
  change some (target.map (MvPolynomial.eval₂Hom coeffQ assignment))=
    gateListRingValues (constantParameterAssignment C.constantLabels vars (fun cs => coeffP (P.scalar cs)))
      (fun cs => coeffQ (Q.scalar cs)) (constantParameterCircuit C).gates at hQ
  rw [constant_parameter_ring_run] at hQ
  have hMaps : source.map (MvPolynomial.eval₂Hom coeffP vars)=
      target.map (MvPolynomial.eval₂Hom coeffQ assignment) := Option.some.inj (hP.trans hQ.symm)
  intro o
  rw [hTargetFamily o,hSourceFamily o]
  have h := congrArg (fun xs : List R => (xs[C.outputs[o]]?).getD 0) hMaps
  change (MvPolynomial.eval₂Hom coeffQ assignment) ((target[C.outputs[o]]?).getD 0)=
    (MvPolynomial.eval₂Hom coeffP vars) ((source[C.outputs[o]]?).getD 0)
  simpa only [ring_hom_list_lookup] using h.symm
end APSCounting893.Main
end Component_6

open APSCounting893.Main
theorem solution {R : Type} [CommRing R]
    (P Q : CoefficientPresentation) {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit P C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (coeffP : P.Field →+* R) (coeffQ : Q.Field →+* R) (vars : Fin n → R) :
    let assignment := constantParameterAssignment C.constantLabels vars
      (fun cs => coeffP (P.scalar cs))
    ∀ o : Fin C.outputs.length,
      MvPolynomial.eval₂ coeffQ assignment
        (circuitPolynomials Q (constantParameterCircuit C) o)=
      MvPolynomial.eval₂ coeffP vars (circuitPolynomials P C o) := by
  exact APSCounting893.Main.constant_parameter_circuit_evaluation_proof P Q C hValid hNoDiv coeffP coeffQ vars
