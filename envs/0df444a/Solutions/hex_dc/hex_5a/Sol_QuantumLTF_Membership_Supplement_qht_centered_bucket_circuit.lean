-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_centered_bucket_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T23:40:00.670387+00:00
-- url     : https://prove2.me/submissions/218a7423-1916-438c-b619-dd4a4c15ae73

import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_26.hex_4c.Def_Section5Verified_Section5ReversibleBooleanCompiler
import Theorems.hex_c5.hex_d0.Thm_section5_boolCircuit_reversible_compile

open QAlgorithms QuantumLTF.Membership Thm49Primitives Matrix
open QuantumLTF.Example QuantumLTF.Membership.Supplement
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem map_unitary {n m : ℕ} (e : Fin n ↪ Fin m) (f : Circuit gates12 n) :
    Circuit.unitary (f.map (Thm49Primitives.GateApp.mapWires e)) = embedOp f.unitary e := by
  induction f with
  | nil => simp [Circuit.unitary,embedOp_one]
  | cons g f ih =>
    simp only [List.map_cons,circuit_unitary_cons]
    rw [ih,embedOp_mul,embedOp_embedOp]
    rfl

private noncomputable def fillOn {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m)
    (x : Qubits n) (i : Fin m) : Bool :=
  if h : i ∈ Set.range e then x h.choose else y i

private theorem fillOn_inside {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m)
    (x : Qubits n) (j : Fin n) : fillOn e y x (e j) = x j := by
  classical
  unfold fillOn
  let h : e j ∈ Set.range e := ⟨j,rfl⟩
  rw [dif_pos h,e.injective h.choose_spec]

private theorem fillOn_outside {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m)
    (x : Qubits n) {i : Fin m} (h : i ∉ Set.range e) : fillOn e y x i = y i := by
  classical
  exact dif_neg h

private theorem ket_coordinate {n : ℕ} (C : Circuit gates12 n) (y z : Qubits n) :
    act C.unitary (ket z) y = C.unitary y z := by
  classical
  change (∑ j, C.unitary y j * (ket z : EuclideanSpace ℂ _) j) = _
  simp [ket,mul_ite]

private theorem act_embed_ket {n m : ℕ} (e : Fin n ↪ Fin m) (C : Circuit gates12 n) (y z : Qubits m) :
    act (Circuit.unitary (C.map (Thm49Primitives.GateApp.mapWires e))) (ket z) y =
      if ∀ i ∉ Set.range e, y i = z i then act C.unitary (ket (z ∘ e)) (y ∘ e) else 0 := by
  rw [ket_coordinate, map_unitary, embedOp, Matrix.of_apply]
  simp only [ket_coordinate]
private theorem invert_eq {n : ℕ} (C : Circuit gates12 n) :
    Circuit.unitary (C.reverse.map Thm49Primitives.GateApp.adj) = star C.unitary := by
  induction C with
  | nil => simp [Circuit.unitary]
  | cons G C ih =>
    rw [List.reverse_cons,List.map_append,circuit_unitary_append,ih]
    simp [circuit_unitary_cons,Circuit.unitary,Thm49Primitives.GateApp.adj,embedOp_star]

private theorem embed_to_exact {n m : ℕ} (e : Fin n ↪ Fin m)
    (C : Circuit gates12 n) : ∀ x y, (∀ i ∉ Set.range e, x i = y i) →
      Circuit.unitary (C.map (Thm49Primitives.GateApp.mapWires e)) x y =
      C.unitary (x ∘ e) (y ∘ e) := by
  intro x y h
  rw [map_unitary,embedOp,Matrix.of_apply,if_pos h]

private theorem matrix_of_toffoli :
    section5_toffoli_gate.mat = toffoliMat := by
  classical
  change (section5_toffoli_gate.mat : Matrix (Qubits 3) (Qubits 3) ℂ) = toffoliMat
  apply Matrix.ext
  intro (y : Qubits 3) (z : Qubits 3)
  have E : y = ![z 0, z 1, xor (z 2) (z 0 && z 1)] ↔
      y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = xor (z 2) (z 0 && z 1) := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h₀,h₁,h₂⟩
      funext i
      fin_cases i <;> simp [h₀,h₁,h₂]
  change (if y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = xor (z 2) (z 0 && z 1) then 1 else 0 : ℂ) = _
  unfold toffoliMat permMat
  simp [E]

private theorem realize_rev_gate {m : ℕ} (g : GateApp gatesRev m) :
    ∃ C : Circuit gates12 m, C.size ≤ 5 ∧ C.unitary = embedOp g.gate.mat g.wires ∧
      ∀ x : Qubits m, ∃ y, act C.unitary (ket x) = ket y := by
  classical
  rcases g with ⟨g,hg,e⟩
  have hg' : g = Gate.ofMatrix1 pauliX ∨ g = Gate.ofMatrix2 cnot ∨ g = section5_toffoli_gate := by
    simpa [gatesRev,section5_toffoli_gate] using hg
  rcases hg' with rfl | rfl | rfl
  · change Fin 1 ↪ Fin m at e
    have H : e = wire1Emb (e 0) := by
      ext i
      fin_cases i
      rfl
    refine ⟨(pauliXGate (e 0)).toCircuit,by simp [pauliXGate,Circuit.size,LayeredCircuit.toCircuit,LayeredCircuit.single],?_,?_⟩
    · change (pauliXGate (e 0)).unitary = _
      rw [H]
      rw [pauliXGate,LayeredCircuit.single_unitary]
      rfl
    · intro x
      exact ⟨_,act_pauliXGate_ket _ _⟩
  · change Fin 2 ↪ Fin m at e
    have h : e 0 ≠ e 1 := fun H => (by decide : (0:Fin 2) ≠ 1) (e.injective H)
    have H : e = wire2Emb (e 0) (e 1) h := by ext i; fin_cases i <;> rfl
    refine ⟨(cnotGate (e 0) (e 1) h).toCircuit,
      by simp [cnotGate,Circuit.size,LayeredCircuit.toCircuit,LayeredCircuit.single],?_,?_⟩
    · change (cnotGate (e 0) (e 1) h).unitary = _
      rw [cnotGate,LayeredCircuit.single_unitary]
      change embedOp (Gate.ofMatrix2 cnot).mat (wire2Emb (e 0) (e 1) h) = _
      rw [← H]
    · intro x
      exact ⟨_,act_cnotGate_ket _ _ _ _⟩
  · change Fin 3 ↪ Fin m at e
    have h₀₁ : e 0 ≠ e 1 := fun H => (by decide : (0:Fin 3) ≠ 1) (e.injective H)
    have h₀₂ : e 0 ≠ e 2 := fun H => (by decide : (0:Fin 3) ≠ 2) (e.injective H)
    have h₁₂ : e 1 ≠ e 2 := fun H => (by decide : (1:Fin 3) ≠ 2) (e.injective H)
    have H : e = wire3Emb (e 0) (e 1) (e 2) h₀₁ h₀₂ h₁₂ := by ext i; fin_cases i <;> rfl
    let T := toffoliOn (e 0) (e 1) (e 2) h₀₁ h₀₂ h₁₂
    have Hs : T.toCircuit.size = 5 := toffoliOn_size _ _ _ _ _ _
    refine ⟨T.toCircuit,Hs.le,?_,?_⟩
    · change T.unitary = embedOp section5_toffoli_gate.mat e
      unfold T toffoliOn
      rw [LayeredCircuit.mapWires_unitary,toffoli3_unitary,matrix_of_toffoli,← H]
      rfl
    · intro x
      exact ⟨_,act_toffoliOn_ket _ _ _ _ _ _ _⟩

private theorem realize_rev_circuit {m : ℕ} (C : Circuit gatesRev m) :
    ∃ V : Circuit gates12 m, V.size ≤ 5*C.size ∧ V.unitary = C.unitary ∧
      ∀ x : Qubits m, ∃ y, act V.unitary (ket x) = ket y := by
  induction C with
  | nil => exact ⟨[],by simp [Circuit.size],rfl,fun x => ⟨x,by rw [circuit_unitary_nil,act_one]⟩⟩
  | cons g rest ih =>
    obtain ⟨V,hV,hVu,hVa⟩ := realize_rev_gate g
    obtain ⟨W,hW,hWu,hWa⟩ := ih
    refine ⟨V++W,?_,?_,?_⟩
    · simp only [Circuit.size,List.length_append,List.length_cons] at *
      omega
    · rw [circuit_unitary_append,hVu,hWu,circuit_unitary_cons]
    · intro x
      obtain ⟨y,hy⟩ := hVa x
      obtain ⟨z,hz⟩ := hWa y
      exact ⟨z,by rw [circuit_unitary_append,act_mul,hy,hz]⟩


private def bookend (n a b : ℕ) : Fin (n+b) ↪ Fin (n+(a+b)) :=
  ⟨Fin.addCases (Fin.castAdd (a+b)) (fun j => Fin.natAdd n (Fin.natAdd a j)),by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j H => ?_) (fun j H => ?_) j <;>
      simp only [Fin.addCases_left,Fin.addCases_right] at H
    · exact congrArg (Fin.castAdd b) (Fin.ext (congrArg (fun z : Fin (n+(a+b)) => z.val) H))
    · have h := congrArg Fin.val H
      simp only [Fin.val_castAdd,Fin.val_natAdd] at h
      omega
    · have h := congrArg Fin.val H
      simp only [Fin.val_castAdd,Fin.val_natAdd] at h
      omega
    · exact congrArg (Fin.natAdd n) (Fin.ext (by
        have h := congrArg Fin.val H
        simp only [Fin.val_natAdd] at h
        omega))⟩

private def front (n a b : ℕ) : Fin (n+a) ↪ Fin (n+(a+b)) :=
  ⟨fun i => ⟨i.val,by have := i.isLt; omega⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin (n+(a+b)) => z.val) h)⟩

private def middle (n a b : ℕ) (j : Fin a) : Fin (n+(a+b)) :=
  Fin.natAdd n (j.castAdd b)

private def tail (n a b : ℕ) (j : Fin b) : Fin (n+(a+b)) :=
  Fin.natAdd n (Fin.natAdd a j)

@[simp] private theorem bookend_left (n a b : ℕ) (j : Fin n) :
    bookend n a b (Fin.castAdd b j) = Fin.castAdd (a+b) j := by
  change Fin.addCases (motive := fun _ => Fin (n+(a+b))) (Fin.castAdd (a+b))
    (fun t : Fin b => Fin.natAdd n (Fin.natAdd a t)) (Fin.castAdd b j) = _
  exact Fin.addCases_left ..

@[simp] private theorem bookend_right (n a b : ℕ) (j : Fin b) :
    bookend n a b (Fin.natAdd n j) = tail n a b j := by
  change Fin.addCases (motive := fun _ => Fin (n+(a+b))) (Fin.castAdd (a+b))
    (fun t : Fin b => Fin.natAdd n (Fin.natAdd a t)) (Fin.natAdd n j) = _
  exact Fin.addCases_right ..

private theorem bookend_outside (n a b : ℕ) (i : Fin (n+(a+b))) :
    i ∉ Set.range (bookend n a b) ↔ ∃ j, middle n a b j = i := by
  constructor
  · intro h
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i h
    · exact False.elim (hj ⟨j.castAdd b,bookend_left n a b j⟩)
    · refine Fin.addCases (fun t _ => ⟨t,rfl⟩) (fun t ht => ?_) j hj
      exact False.elim (ht ⟨Fin.natAdd n t,bookend_right n a b t⟩)
  · rintro ⟨j,rfl⟩ ⟨x,hx⟩
    refine Fin.addCases (fun t ht => ?_) (fun t ht => ?_) x hx
    · rw [bookend_left] at ht
      have hh := congrArg Fin.val ht
      simp only [Fin.val_castAdd,middle,Fin.val_natAdd] at hh
      omega
    · rw [bookend_right] at ht
      have hh := congrArg Fin.val ht
      simp only [tail,Fin.val_castAdd,middle,Fin.val_natAdd] at hh
      omega


private theorem basis_map_inj {m : ℕ} (U : Circuit gates12 m) (f : Qubits m → Qubits m)
    (hf : ∀ x, act U.unitary (ket x) = ket (f x)) : Function.Injective f := by
  classical
  intro x y he
  have H := calc
    act U.unitary (ket x) = ket (f x) := hf x
    _ = ket (f y) := congrArg ket he
    _ = act U.unitary (ket y) := (hf y).symm
  have hu := Matrix.mem_unitaryGroup_iff'.mp (circuit_unitary_mem_unitaryGroup U)
  have he' := congrArg (act (star U.unitary)) H
  rw [← act_mul,← act_mul,hu,act_one,act_one] at he'
  by_contra hn
  have he'' := congrFun (congrArg (fun a : EuclideanSpace ℂ _ => a.ofLp) he') x
  simp [ket,PiLp.single_apply,hn,Ne.symm hn] at he''

private theorem basis_embed_action {n m : ℕ} (U : Circuit gates12 n) (e : Fin n ↪ Fin m)
    (f : Qubits n → Qubits n) (hf : ∀ x, act U.unitary (ket x) = ket (f x))
    (x : Qubits m) :
    act (Circuit.unitary (U.map (Thm49Primitives.GateApp.mapWires e))) (ket x) =
      ket (fillOn e x (f (x ∘ e))) := by
  classical
  ext y
  rw [act_embed_ket,hf]
  have E : y = fillOn e x (f (x ∘ e)) ↔
      (∀ i ∉ Set.range e, y i=x i) ∧ y ∘ e = f (x ∘ e) := by
    constructor
    · rintro rfl
      exact ⟨fun i hi => fillOn_outside _ _ _ hi,funext (fillOn_inside _ _ _)⟩
    · rintro ⟨h₁,h₂⟩
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        exact (congrFun h₂ j).trans (fillOn_inside _ _ _ _).symm
      · rw [fillOn_outside _ _ _ hi,h₁ _ hi]
  by_cases H : ∀ i ∉ Set.range e, y i=x i
  · rw [if_pos H]
    by_cases H' : y ∘ e = f (x ∘ e)
    · rw [show y = fillOn e x (f (x ∘ e)) from E.mpr ⟨H,H'⟩,show
        fillOn e x (f (x ∘ e)) ∘ e = f (x ∘ e) from funext (fillOn_inside _ _ _)]
      simp [ket]
    · have h' : y ≠ fillOn e x (f (x ∘ e)) := fun K => H' (E.mp K).2
      simp [ket,PiLp.single_apply,H',Ne.symm H',h',Ne.symm h']
  · have h' : y ≠ fillOn e x (f (x ∘ e)) := fun K => H (E.mp K).1
    rw [if_neg H]
    simp [ket,h',Ne.symm h']

private theorem uncompute_coordinate {m : ℕ} (V : Circuit gates12 m) (f : Qubits m → Qubits m)
    (hv : ∀ x, act V.unitary (ket x) = ket (f x))
    (ψ : EuclideanSpace ℂ (Qubits m)) (y : Qubits m) :
    act (star V.unitary) ψ y = ψ (f y) := by
  classical
  change (∑ j, star (V.unitary j y) * ψ j) = _
  have E (j : Qubits m) : V.unitary j y = (ket (f y) : EuclideanSpace ℂ _) j := by
    rw [← ket_coordinate V,hv]
  simp [E,ket,PiLp.single_apply,apply_ite,ite_mul]

private theorem conjugate_basis_entry {m : ℕ} (V W : Circuit gates12 m)
    (f : Qubits m → Qubits m) (hf : ∀ x, act V.unitary (ket x) = ket (f x))
    (x y : Qubits m) :
    let Vrev := V.reverse.map Thm49Primitives.GateApp.adj
    act (Circuit.unitary ((V++W)++Vrev)) (ket x) y =
      act W.unitary (ket (f x)) (f y) := by
  intro Vrev
  rw [circuit_unitary_append,circuit_unitary_append,act_mul,act_mul,hf,show
    Circuit.unitary Vrev = star V.unitary from invert_eq V,
    uncompute_coordinate _ _ hf]

private theorem embedded_basis_spectators {n m : ℕ} (e : Fin n ↪ Fin m)
    (f : Qubits n → Qubits n) (hf : Function.Injective f)
    (x y : Qubits m) :
    (fillOn e x (f (x ∘ e)) ∘ e = fillOn e y (f (y ∘ e)) ∘ e) ↔ x ∘ e = y ∘ e := by
  have H (z : Qubits m) : fillOn e z (f (z ∘ e)) ∘ e = f (z ∘ e) :=
    funext (fillOn_inside _ _ _)
  rw [H,H]
  exact ⟨fun h => hf h,congrArg f⟩

private theorem embedded_basis_middle {n a b : ℕ} (f : Qubits (n+b) → Qubits (n+b))
    (x : Qubits (n+(a+b))) (j : Fin a) :
    fillOn (bookend n a b) x (f (x ∘ bookend n a b)) (middle n a b j) =
      x (middle n a b j) :=
  fillOn_outside _ _ _ ((bookend_outside _ _ _ _).mpr ⟨j,rfl⟩)

private theorem bookend_clean {n a b : ℕ} (x : Qubits n) :
    Fin.append x (fun _ : Fin (a+b) => false) ∘ bookend n a b =
      Fin.append x (fun _ : Fin b => false) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Function.comp_def,tail]


namespace HermiteWordCircuit

/-- A topologically ordered prefix of the program, with safe wire references. -/
structure Prefix (n : ℕ) where
  gates : List BoolGate
  valid : ∀ i : Fin gates.length, (gates.get i).a < n+i ∧
    ((gates.get i).op = .not ∨ (gates.get i).b < n+i)

abbrev Wire {n : ℕ} (P : Prefix n) := Fin (n+P.gates.length)

namespace Prefix

def empty (n : ℕ) : Prefix n := ⟨[], fun i => Fin.elim0 i⟩

def toCircuit {n m : ℕ} (P : Prefix n) (outs : Fin m → Wire P) : BoolCircuit n m :=
  ⟨P.gates, fun i => (outs i).val⟩

theorem toCircuit_valid {n m : ℕ} (P : Prefix n) (outs : Fin m → Wire P) :
    (P.toCircuit outs).WellFormed :=
  ⟨P.valid, fun i => (outs i).isLt⟩

def exec (vals : List Bool) (g : BoolGate) : List Bool := vals ++ [g.value vals]

def values {n : ℕ} (P : Prefix n) (input : Fin n → Bool) : List Bool :=
  P.gates.foldl exec (List.ofFn input)

theorem run_length (gs : List BoolGate) (vs : List Bool) :
    (gs.foldl exec vs).length = vs.length+gs.length := by
  induction gs generalizing vs with
  | nil => simp
  | cons g gs ih => simp [exec, ih, Nat.add_assoc, Nat.add_comm 1]

theorem values_length {n : ℕ} (P : Prefix n) (input : Fin n → Bool) :
    (P.values input).length = n+P.gates.length := by
  simp [values,run_length]

def bit {n : ℕ} (P : Prefix n) (input : Fin n → Bool) (w : Wire P) : Bool :=
  (P.values input).getD w.val false

def append {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P) : Prefix n where
  gates := P.gates ++ [⟨op,a,b⟩]
  valid i := by
    by_cases h : i.val < P.gates.length
    · simpa only [List.get_eq_getElem, List.getElem_append_left h] using P.valid ⟨i.val,h⟩
    · have h' : i.val = P.gates.length := by
        have hi := i.isLt
        simp at hi
        omega
      have hg : (P.gates ++ [(⟨op,a,b⟩ : BoolGate)]).get i = (⟨op,a,b⟩ : BoolGate) := by
        simp only [List.get_eq_getElem,h']
        rw [List.getElem_append_right (le_refl _)]
        simpa
      rw [hg]
      exact ⟨by simpa only [h'] using a.isLt,Or.inr (by simpa only [h'] using b.isLt)⟩

theorem append_length {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P) :
    (P.append op a b).gates.length = P.gates.length+1 := by simp [append]

def lift {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P) (w : Wire P) :
    Wire (P.append op a b) :=
  ⟨w.val, by rw [append_length]; have := w.isLt; omega⟩

def last {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P) :
    Wire (P.append op a b) :=
  ⟨n+P.gates.length, by rw [append_length]; omega⟩

theorem append_values {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P)
    (input : Fin n → Bool) :
    (P.append op a b).values input =
      P.values input ++ [(⟨op,a,b⟩ : BoolGate).value (P.values input)] := by
  simp [values,append,List.foldl_append,exec]

@[simp] theorem lift_bit {n : ℕ} (P : Prefix n) (op : BoolOp) (a b w : Wire P)
    (input : Fin n → Bool) :
    (P.append op a b).bit input (P.lift op a b w) = P.bit input w := by
  unfold bit
  rw [append_values]
  apply List.getD_append
  rw [values_length]
  exact w.isLt

@[simp] theorem last_bit {n : ℕ} (P : Prefix n) (op : BoolOp) (a b : Wire P)
    (input : Fin n → Bool) :
    (P.append op a b).bit input (P.last op a b) =
      match op with
      | .and => P.bit input a && P.bit input b
      | .or => P.bit input a || P.bit input b
      | .not => !P.bit input a := by
  unfold bit
  rw [append_values]
  change ((P.values input) ++ [_]).getD (n+P.gates.length) false = _
  have h := values_length P input
  rw [List.getD_append_right _ _ _ _ h.le,show n+P.gates.length-(P.values input).length = 0 by omega]
  cases op <;> rfl

theorem starts_with_inputs {n : ℕ} (P : Prefix n) (input : Fin n → Bool) (i : Fin n) :
    P.bit input ⟨i, by have := i.isLt; omega⟩ = input i := by
  have H (gs : List BoolGate) (xs : List Bool) (j : ℕ) (hj : j < xs.length) :
      (gs.foldl exec xs).getD j false = xs.getD j false := by
    induction gs generalizing xs with
    | nil => rfl
    | cons h t ih =>
        rw [List.foldl_cons,ih]
        · exact List.getD_append _ _ _ _ hj
        · simp [exec]; omega
  unfold bit values
  rw [H _ _ _ (by simpa using i.isLt)]
  simp

def digit (x : Bool) : ℕ := if x then 1 else 0

/-- The comparison processes a fixed threshold from low to high bits. -/
def compareConst {n : ℕ} (P : Prefix n) (yes : Wire P) {m : ℕ}
    (a : Fin m → Wire P) (t : Fin m → Bool) :
    Σ Q : Prefix n, (Wire P → Wire Q) × Wire Q :=
  match m with
  | 0 => ⟨P,id,yes⟩
  | m+1 =>
      let S := P.compareConst yes (fun j : Fin m => a j.succ) (fun j : Fin m => t j.succ)
      let e := S.2.1
      let g := if t 0 then BoolOp.and else BoolOp.or
      let Q := S.1.append g (e (a 0)) S.2.2
      ⟨Q, S.1.lift g (e (a 0)) S.2.2 ∘ e, S.1.last g (e (a 0)) S.2.2⟩
termination_by m

theorem compareConst_size {n m : ℕ} (P : Prefix n) (yes : Wire P)
    (a : Fin m → Wire P) (t : Fin m → Bool) :
    (P.compareConst yes a t).1.gates.length = P.gates.length+m := by
  induction m with
  | zero => rw [compareConst]; rfl
  | succ m ih => rw [compareConst,append_length,ih]; omega

@[simp] theorem compareConst_lift_bit {n m : ℕ} (P : Prefix n) (yes w : Wire P)
    (a : Fin m → Wire P) (t : Fin m → Bool) (input : Fin n → Bool) :
    (P.compareConst yes a t).1.bit input ((P.compareConst yes a t).2.1 w) = P.bit input w := by
  induction m with
  | zero => rw [compareConst]; rfl
  | succ m ih => rw [compareConst]; simp only [Function.comp_apply,lift_bit,ih]

def valueBE : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m+1, w => 2^m*digit (w 0)+valueBE (fun i : Fin m => w i.succ)

theorem valueBE_limit {m : ℕ} (w : Fin m → Bool) : valueBE w < 2^m := by
  induction m with
  | zero => simp [valueBE]
  | succ m ih =>
      have H := ih (fun i : Fin m => w i.succ)
      simp only [valueBE,pow_succ]
      cases w 0 <;> simp [digit] <;> omega

theorem compareConst_correct {n m : ℕ} (P : Prefix n) (yes : Wire P)
    (a : Fin m → Wire P) (t : Fin m → Bool) (input : Fin n → Bool)
    (hyes : P.bit input yes = true) :
    let T := P.compareConst yes a t
    T.1.bit input T.2.2 = decide (valueBE t ≤ valueBE (P.bit input ∘ a)) := by
  induction m with
  | zero => rw [compareConst]; simpa [valueBE] using hyes
  | succ m ih =>
      rw [compareConst]
      let a' : Fin m → Wire P := fun i => a i.succ
      let t' : Fin m → Bool := fun i => t i.succ
      have h := ih a' t'
      have hs := valueBE_limit t'
      have hw := valueBE_limit (P.bit input ∘ a')
      have goal :
          (match (if t 0 then BoolOp.and else BoolOp.or) with
          | .and => P.bit input (a 0) && decide (valueBE t' ≤ valueBE (P.bit input ∘ a'))
          | .or => P.bit input (a 0) || decide (valueBE t' ≤ valueBE (P.bit input ∘ a'))
          | .not => !P.bit input (a 0)) =
            decide (valueBE t ≤ valueBE (P.bit input ∘ a)) := by
        change _ = decide (2^m*digit (t 0)+valueBE t' ≤
          2^m*digit (P.bit input (a 0))+valueBE (P.bit input ∘ a'))
        cases t 0 <;> cases P.bit input (a 0) <;> simp [digit] <;> omega
      simp only [last_bit, compareConst_lift_bit]
      rw [show (P.compareConst yes a' t').1.bit input (P.compareConst yes a' t').2.2 =
        decide (valueBE t' ≤ valueBE (P.bit input ∘ a')) from h]
      exact goal

def compareAll {n m : ℕ} (P : Prefix n) (yes : Wire P)
    (a : Fin m → Wire P) {r : ℕ} (ts : Fin r → Fin m → Bool) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin r → Wire Q) :=
  match r with
  | 0 => ⟨P,id,Fin.elim0⟩
  | r+1 =>
      let S := P.compareConst yes a (ts 0)
      let e := S.2.1
      let T := S.1.compareAll (e yes) (e ∘ a) (fun j : Fin r => ts j.succ)
      ⟨T.1,T.2.1 ∘ e,Fin.cons (T.2.1 S.2.2) T.2.2⟩
termination_by r

theorem compareAll_size {n m r : ℕ} (P : Prefix n) (yes : Wire P)
    (a : Fin m → Wire P) (ts : Fin r → Fin m → Bool) :
    (P.compareAll yes a ts).1.gates.length = P.gates.length+r*m := by
  induction r generalizing P with
  | zero => simp [compareAll]
  | succ r ih => rw [compareAll,ih,compareConst_size,Nat.add_mul]; omega

@[simp] theorem compareAll_lift_bit {n m r : ℕ} (P : Prefix n) (yes w : Wire P)
    (a : Fin m → Wire P) (ts : Fin r → Fin m → Bool) (x : Fin n → Bool) :
    (P.compareAll yes a ts).1.bit x ((P.compareAll yes a ts).2.1 w) = P.bit x w := by
  induction r generalizing P with
  | zero => rw [compareAll]; rfl
  | succ r ih => rw [compareAll]; simp only [Function.comp_apply,ih,compareConst_lift_bit]

theorem compareAll_correct {n m r : ℕ} (P : Prefix n) (yes : Wire P)
    (a : Fin m → Wire P) (ts : Fin r → Fin m → Bool) (x : Fin n → Bool)
    (hy : P.bit x yes = true) :
    ∀ j, (P.compareAll yes a ts).1.bit x ((P.compareAll yes a ts).2.2 j) =
      decide (valueBE (ts j) ≤ valueBE (P.bit x ∘ a)) := by
  induction r generalizing P with
  | zero => intro j; exact Fin.elim0 j
  | succ r ih =>
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [compareAll]
        simp only [Fin.cons_zero,compareAll_lift_bit]
        exact compareConst_correct P yes a (ts 0) x hy
      · rw [compareAll]
        simp only [Fin.cons_succ]
        let S := P.compareConst yes a (ts 0)
        let e := S.2.1
        have h : S.1.bit x (e yes) = true := by simpa [S,e] using hy
        have he : S.1.bit x ∘ (e ∘ a) = P.bit x ∘ a := by
          funext i; simp [S,e]
        rw [ih S.1 (e yes) (e ∘ a) (fun j => ts j.succ) h,he]

end Prefix
end HermiteWordCircuit

open QuantumLTF.Example HermiteWordCircuit

private theorem valueBE_bitsValue {q : ℕ} (x : Qubits q) : Prefix.valueBE x = bitsValue x := by
  induction q with
  | zero => simp [Prefix.valueBE,bitsValue]
  | succ q ih =>
      rw [Prefix.valueBE,ih,bitsValue]
      conv_rhs => rw [bitsValue,Fin.sum_univ_succ]
      congr 1
      · cases x 0 <;> simp [Prefix.digit]
      · apply Finset.sum_congr rfl
        intro j _
        have H : q+1-1-(j.succ).val = q-1-j.val := by simp; omega
        rw [H]

theorem oscillator_centered_bucket_comparators (q r : ℕ) (hq : 0 < q)
    (T : Fin r → ℕ) (hT : ∀ i, T i < 2^q) :
    ∃ B : BoolCircuit q r, B.WellFormed ∧ B.size = 2+r*q ∧
      ∀ (x : Qubits q) (i : Fin r), B.eval x i = decide (T i ≤ bitsValue x) := by
  let P := Prefix.empty q
  let a : Fin q → Wire P := fun i => ⟨i.val,by simpa [P,Prefix.empty] using i.isLt⟩
  let w := a ⟨0,hq⟩
  let P₁ := P.append .not w w
  let w' := P.lift .not w w w
  let z := P.last .not w w
  let P₂ := P₁.append .or w' z
  let yes := P₁.last .or w' z
  let a₂ : Fin q → Wire P₂ := P₁.lift .or w' z ∘ P.lift .not w w ∘ a
  let C := P₂.compareAll yes a₂ (fun i => natToBits q (T i))
  use C.1.toCircuit C.2.2
  refine ⟨Prefix.toCircuit_valid _ _,?_,?_⟩
  · change C.1.gates.length = _
    dsimp only [C]
    rw [Prefix.compareAll_size]
    have hn : P₂.gates.length = 2 := by
      dsimp only [P₂,P₁]
      rw [Prefix.append_length,Prefix.append_length]
      rfl
    rw [hn]
  · intro x i
    have H : P₂.bit x yes = true := by
      change (P₁.append .or w' z).bit x (P₁.last .or w' z) = true
      rw [Prefix.last_bit]
      rw [show P₁.bit x w' = P.bit x w from Prefix.lift_bit P .not w w w x,
        show P₁.bit x z = !P.bit x w from Prefix.last_bit P .not w w x]
      cases P.bit x w <;> decide
    have H' : P₂.bit x ∘ a₂ = x := by
      funext i
      change (P₁.append .or w' z).bit x (P₁.lift .or w' z (P.lift .not w w (a i))) = x i
      rw [Prefix.lift_bit]
      change (P.append .not w w).bit x (P.lift .not w w (a i)) = x i
      rw [Prefix.lift_bit]
      exact Prefix.starts_with_inputs P x i
    have H'' : bitsValue (natToBits q (T i)) = T i := by
      change bitsToNat (natToBits q (T i)) = T i
      rw [← bitsEquivFin_apply]
      simp only [natToBits,Equiv.apply_symm_apply,Nat.mod_eq_of_lt (hT i)]
    change C.1.bit x (C.2.2 i) = _
    rw [Prefix.compareAll_correct _ _ _ _ _ H,H',valueBE_bitsValue,valueBE_bitsValue,H'']

theorem oscillator_bits_append {n m : ℕ} (a : Qubits n) (b : Qubits m) :
    bitsValue (Fin.append a b) = bitsValue a*2^m+bitsValue b := by
  unfold bitsValue
  rw [Fin.sum_univ_add,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.append_left]
    have h : n+m-1-(i.castAdd m).val = (n-1-i.val)+m := by
      have := i.isLt
      simp
      omega
    rw [h,pow_add]
    split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro i _
    rw [Fin.append_right]
    have h : n+m-1-(Fin.natAdd n i).val = m-1-i.val := by simp; omega
    rw [h]

theorem oscillator_bits_limit {n : ℕ} (x : Qubits n) : bitsValue x < 2^n := by
  have H := (bitsEquivFin n x).isLt
  simpa [bitsEquivFin_apply,bitsValue,bitsToNat] using H

theorem oscillator_bits_zero (n : ℕ) : bitsValue (fun _ : Fin n => false) = 0 := by
  simp [bitsValue]

theorem oscillator_bits_one (n : ℕ) : bitsValue (fun _ : Fin n => true) = 2^n-1 := by
  induction n with
  | zero => simp [bitsValue]
  | succ n ih =>
      have H : (fun _ : Fin (n+1) => true) =
          Fin.append (fun _ : Fin n => true) (fun _ : Fin 1 => true) := by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      rw [H,oscillator_bits_append,ih]
      have h : bitsValue (fun _ : Fin 1 => true) = 1 := by decide
      rw [h,pow_succ]
      have := Nat.two_pow_pos n
      omega

theorem oscillator_bucket_code (m r : ℕ) (s : Qubits 1) (b : Qubits r) :
    bitsValue (Fin.append s (Fin.append (fun _ : Fin m => !s 0) b)) =
      (2^m-1)*2^r + (if s 0 then 2^r else 0)+bitsValue b := by
  rw [oscillator_bits_append,oscillator_bits_append,pow_add]
  cases h : s 0 <;> simp only [h, Bool.not_false, Bool.not_true, ↓reduceIte]
  · have hs : s = fun _ => false := funext (fun i => by fin_cases i; exact h)
    rw [hs,oscillator_bits_zero,oscillator_bits_one]
    simp
  · have hs : s = fun _ => true := funext (fun i => by fin_cases i; exact h)
    rw [hs,oscillator_bits_one,oscillator_bits_zero]
    have h₂ : (2^m-1)*2^r+2^r = 2^m*2^r := by
      have h₀ : 0 < 2^m := Nat.two_pow_pos _
      calc
        _ = (2^m-1+1)*2^r := by ring
        _ = _ := by congr 1; omega
    simp
    rw [h₂]

theorem oscillator_bucket_code_bounds (m r : ℕ) (s : Qubits 1) (b : Qubits r) :
    let j := bitsValue (Fin.append s (Fin.append (fun _ : Fin m => !s 0) b))
    2^(m+r) ≤ j+2^r ∧ j < 2^(m+r)+2^r := by
  intro j
  have h := oscillator_bucket_code m r s b
  change j = _ at h
  have h₂ : (2^m-1)*2^r+2^r = 2^(m+r) := by
    rw [pow_add]
    have h₀ : 0 < 2^m := Nat.two_pow_pos _
    calc
      _ = (2^m-1+1)*2^r := by ring
      _ = _ := by congr 1; omega
  have h₃ := oscillator_bits_limit b
  split_ifs at h <;> omega

theorem oscillator_bucket_free_threshold (q j k : ℕ) :
    q-j < (q+(k+1).log2)/2+2 ↔ 2^(2*(q-j-1)-q) ≤ k+1 := by
  have H (s : ℕ) : s ≤ (k+1).log2 ↔ 2^s ≤ k+1 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k+1 ≠ 0)).symm.symm
  rw [← H]
  omega

theorem oscillator_bits_injective {q : ℕ} : Function.Injective (bitsValue (q := q)) := by
  intro u v h
  apply (bitsEquivFin q).injective
  apply Fin.ext
  simpa [bitsEquivFin_apply,bitsValue,bitsToNat] using h

/-- Every sample in the centered interval has the prescribed sign-extension form. -/
theorem oscillator_bucket_code_iff (m r : ℕ) (z : Qubits (1+(m+r))) :
    (∃ (s : Qubits 1) (b : Qubits r),
      z = Fin.append s (Fin.append (fun _ : Fin m => !s 0) b)) ↔
      2^(m+r) ≤ bitsValue z+2^r ∧ bitsValue z < 2^(m+r)+2^r := by
  constructor
  · rintro ⟨s,b,rfl⟩
    exact oscillator_bucket_code_bounds m r s b
  · intro hz
    let j := bitsValue z
    let h := 2^r
    let c := 2^(m+r)
    let o := (2^m-1)*h
    have hc : o+h = c := by
      have h₂ : 0 < 2^m := Nat.two_pow_pos _
      calc
        _ = (2^m-1+1)*h := by dsimp [o]; ring
        _ = _ := by dsimp [c,h]; rw [pow_add]; congr 1; omega
    let b := if j<c then j-o else j-c
    have hb : b < h := by
      change c ≤ j+h ∧ j < c+h at hz
      dsimp [b]
      split_ifs <;> omega
    let t : Qubits r := (bitsEquivFin r).symm ⟨b,hb⟩
    have ht : bitsValue t = b := by
      have H := bitsEquivFin_apply ((bitsEquivFin r).symm ⟨b,hb⟩)
      rw [Equiv.apply_symm_apply] at H
      exact H.symm
    let s : Qubits 1 := fun _ => decide (c ≤ j)
    refine ⟨s,t,oscillator_bits_injective ?_⟩
    rw [oscillator_bucket_code,ht]
    change j = o+(if decide (c ≤ j) then h else 0)+b
    change c ≤ j+h ∧ j < c+h at hz
    by_cases hj : j<c
    · simp [hj,b,show ¬c ≤ j by omega]
      omega
    · simp [hj,b,show c ≤ j by omega]
      omega

theorem oscillator_bucket_suffix_count (n b : ℕ) :
    ((List.ofFn (fun j : Fin n => decide (b ≤ j.val))).filter id).length = n-b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ,List.filter_cons]
      have h : (fun i : Fin n => decide (b ≤ i.succ.val)) = fun i => decide (b-1 ≤ i.val) := by
        funext i
        simp only [Fin.val_succ,decide_eq_decide]
        omega
      rw [h]
      by_cases hb : b=0
      · have hi : id (decide (b ≤ (0:Fin (n+1)).val)) = true := by simp [hb]
        rw [if_pos hi,List.length_cons,ih]
        omega
      · have hi : ¬id (decide (b ≤ (0:Fin (n+1)).val)) = true := by
          intro H
          exact hb (Nat.eq_zero_of_le_zero (of_decide_eq_true H))
        rw [if_neg hi,ih]
        omega

private theorem oscillator_sqrt2_pow (w : ℕ) :
    ((Real.sqrt 2:ℂ)⁻¹)^w = (Real.sqrt ((2:ℝ)^w):ℂ)⁻¹ := by
  have H : (Real.sqrt 2)^w = Real.sqrt ((2:ℝ)^w) := by
    induction w with
    | zero => simp
    | succ w ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih]
  rw [inv_pow,← Complex.ofReal_pow,H]

private theorem oscillator_code_prefix (m r : ℕ) (z : Qubits (1+(m+r))) :
    (∀ i : Fin (1+(m+r)), 0 < i.val → i.val ≤ m → z i = !(z 0)) ↔
      (∃ (s : Qubits 1) (b : Qubits r),
        z = Fin.append s (Fin.append (fun _ : Fin m => !s 0) b)) := by
  constructor
  · intro h
    let s : Qubits 1 := z ∘ Fin.castAddEmb (m+r)
    let b : Qubits r := fun j => z (Fin.natAdd 1 (Fin.natAdd m j))
    refine ⟨s,b,?_⟩
    funext j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · simp [s,Function.comp_def]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) t
      · simp only [Fin.append_right,Fin.append_left]
        have e : s 0 = z 0 := rfl
        rw [e]
        apply h <;> simp only [Fin.val_natAdd,Fin.val_castAdd] <;> omega
      · simp [b]
  · rintro ⟨s,b,rfl⟩ i hl hu
    have H (j : Fin 1) (hj : 0 < (j.castAdd (m+r)).val) : False := by
      fin_cases j
      exact (lt_irrefl 0) hj
    have H0 : Fin.append s (Fin.append (fun _ : Fin m => !s 0) b) 0 = s 0 := by
      exact Fin.append_left _ _ (0:Fin 1)
    rw [H0]
    revert hl hu
    refine Fin.addCases (fun j hj _ => False.elim (H j hj)) (fun j _ hj => ?_) i
    revert hj
    refine Fin.addCases (fun t _ => ?_) (fun t ht => ?_) j
    · simp
    · simp only [Fin.val_natAdd] at ht
      omega

private theorem oscillator_prefix_iff_bucket (q w : ℕ) (hq : 0 < q)
    (hw : 1 ≤ w) (hwq : w ≤ q) (z : Qubits q) :
    (∀ i : Fin q, 0 < i.val → i.val ≤ q-w → z i = !(z ⟨0,hq⟩)) ↔
      2^(q-1) ≤ bitsValue z+2^(w-1) ∧ bitsValue z < 2^(q-1)+2^(w-1) := by
  let m := q-w
  let r := w-1
  have e : q = 1+(m+r) := by dsimp [m,r]; omega
  have e₁ : q-w = m := rfl
  have e₂ : w-1 = r := rfl
  have e₃ : q-1 = m+r := by omega
  rw [e₁,e₂,e₃]
  clear_value m r
  subst q
  exact (oscillator_code_prefix m r z).trans (oscillator_bucket_code_iff m r z)

open Classical
/-- Write a free sample bit if the predicate holds, or an inverted copy of the sign. -/
private noncomputable def sampleCell {m : ℕ} (p s t : Fin m)
    (hps : p ≠ s) (hpt : p ≠ t) (hst : s ≠ t) : LayeredCircuit m :=
  (ctrlGate1 QAlgorithms.hadamard hadamard_mem_unitaryGroup p t hpt).seq
    ((pauliXGate p).seq
      ((toffoliOn p s t hps hpt hst).seq
        ((cnotGate p t hpt).seq (pauliXGate p))))

private theorem sampleCell_size {m : ℕ} (p s t : Fin m)
    (hps : p ≠ s) (hpt : p ≠ t) (hst : s ≠ t) :
    (sampleCell p s t hps hpt hst).size = 9 := by
  simp [sampleCell,LayeredCircuit.seq_size]

private theorem sampleCell_classical_part {m : ℕ} (p s t : Fin m)
    (hps : p ≠ s) (hpt : p ≠ t) (hst : s ≠ t) (x : Qubits m) :
    act ((pauliXGate p).seq
      ((toffoliOn p s t hps hpt hst).seq
        ((cnotGate p t hpt).seq (pauliXGate p)))).unitary (ket x) =
    ket (Function.update x t (xor (x t) ((!x p) && (!x s)))) := by
  simp only [LayeredCircuit.seq_unitary,act_mul,act_pauliXGate_ket,act_toffoliOn_ket,
    act_cnotGate_ket]
  congr 1
  funext i
  by_cases ht : i = t
  · subst i
    simp [Function.update_of_ne hpt,Function.update_of_ne hpt.symm,Function.update_of_ne hst,Function.update_of_ne hps.symm]
    cases x p <;> cases x s <;> cases x t <;> decide
  · by_cases hp : i = p
    · subst i
      simp [Function.update_of_ne hpt,Function.update_of_ne hpt.symm,Function.update_of_ne hps.symm]
    · simp [Function.update_of_ne ht,Function.update_of_ne hp]

private theorem cell_controlled_h {m : ℕ} (p t : Fin m) (hpt : p ≠ t) (x : Qubits m)
    (hxt : x t = false) :
    act (ctrlGate1 QAlgorithms.hadamard hadamard_mem_unitaryGroup p t hpt).unitary (ket x) =
       if x p then ∑ b : Bool, ((Real.sqrt 2:ℂ)⁻¹) • ket (Function.update x t b)
         else ket x := by
  rw [act_ctrlGate1_ket,hxt]
  cases h : x p
  · rw [if_neg (by simp [h])]
    simp only [h, Bool.false_eq_true, if_false, Fintype.sum_bool, ite_true]
    simp [← hxt]
  · rw [if_pos (by simp [h])]
    apply Finset.sum_congr rfl
    intro b _
    cases b <;> simp [h,QAlgorithms.hadamard,Complex.ofReal_inv]

private theorem sampleCell_ket {m : ℕ} (p s t : Fin m)
    (hps : p ≠ s) (hpt : p ≠ t) (hst : s ≠ t) (x : Qubits m) (hxt : x t = false) :
    act (sampleCell p s t hps hpt hst).unitary (ket x) =
      if x p then ∑ b : Bool, ((Real.sqrt 2:ℂ)⁻¹) • ket (Function.update x t b)
      else ket (Function.update x t (!x s)) := by
  unfold sampleCell
  rw [LayeredCircuit.seq_unitary,act_mul,cell_controlled_h _ _ _ _ hxt]
  cases hx : x p
  · simp only [hx,Bool.false_eq_true,if_false]
    rw [sampleCell_classical_part,hxt,hx]
    simp
  · simp only [hx,if_true,Fintype.sum_bool,act_add,act_smul,sampleCell_classical_part]
    have H (b : Bool) : Function.update (Function.update x t b) t
        (xor ((Function.update x t b) t)
          ((!((Function.update x t b) p)) && (!((Function.update x t b) s)))) =
        Function.update x t b := by
      simp [Function.update_of_ne hpt,Function.update_of_ne hst,hx]
    rw [H false,H true]

private abbrev Allow {m : ℕ} (p : Fin m → Fin m) (s : Fin m) (l : List (Fin m)) : Prop :=
  ∀ t ∈ l, p t ≠ s ∧ p t ≠ t ∧ s ≠ t

private noncomputable def sampleCells {m : ℕ} (p : Fin m → Fin m) (s : Fin m)
    (l : List (Fin m)) (h : Allow p s l) : LayeredCircuit m :=
  match l with
  | [] => LayeredCircuit.id m
  | t::ts =>
    (sampleCell (p t) s t (h t (by simp)).1 (h t (by simp)).2.1 (h t (by simp)).2.2).seq
      (sampleCells p s ts (fun i hi => h i (List.mem_cons_of_mem _ hi)))

private theorem sampleCells_size {m : ℕ} (p : Fin m → Fin m) (s : Fin m)
    (l : List (Fin m)) (h : Allow p s l) :
    (sampleCells p s l h).size = 9*l.length := by
  induction l with
  | nil => simp [sampleCells]
  | cons t ts ih =>
      rw [sampleCells,LayeredCircuit.seq_size,sampleCell_size,ih]
      simp only [List.length_cons]
      omega

private theorem miss_cons {α : Type*} {i t : α} {l : List α} : i ∉ t::l ↔ i ≠ t ∧ i ∉ l := by simp

private def cellSupport {m : ℕ} (p : Fin m → Fin m) (s : Fin m) (l : List (Fin m))
    (x y : Qubits m) : Prop :=
  (∀ i ∉ l, y i = x i) ∧ (∀ t ∈ l, x (p t) = false → y t = !x s)

private theorem cellSupport_cons {m : ℕ} (p : Fin m → Fin m) (s t : Fin m)
    (ts : List (Fin m)) (ht : t ∉ ts) (hst : s ≠ t)
    (hp : ∀ i ∈ ts, p i ≠ t) (x y : Qubits m) (b : Bool) :
    cellSupport p s ts (Function.update x t b) y ↔
      y t = b ∧ (∀ i ∉ t::ts, y i = x i) ∧
        (∀ i ∈ ts, x (p i) = false → y i = !x s) := by
  constructor
  · intro h
    refine ⟨by simpa using h.1 t ht,?_,?_⟩
    · intro i hi
      obtain ⟨hne,hn⟩ := miss_cons.mp hi
      simpa only [Function.update_of_ne hne] using h.1 i hn
    · intro i hi hx
      have H := h.2 i hi
      simpa only [Function.update_of_ne (hp i hi),Function.update_of_ne hst] using
        H (by simpa only [Function.update_of_ne (hp i hi)] using hx)
  · rintro ⟨hb,hrest,hfix⟩
    constructor
    · intro i hi
      by_cases h : i=t
      · subst i; simpa
      · simpa only [Function.update_of_ne h] using hrest i (miss_cons.mpr ⟨h,hi⟩)
    · intro i hi hx
      rw [Function.update_of_ne hst]
      exact hfix i hi (by simpa only [Function.update_of_ne (hp i hi)] using hx)

private theorem weighted_bool_pair (b : Bool) (P : Prop) [Decidable P] (u v : ℂ) :
    u*(if b=true ∧ P then v else 0)+u*(if b=false ∧ P then v else 0) =
      if P then v*u else 0 := by
  classical
  by_cases h : P <;> cases b <;> simp [h,mul_comm]

private theorem sampleCells_column {m : ℕ} (p : Fin m → Fin m) (s : Fin m)
    (l : List (Fin m)) (h : Allow p s l) (hn : l.Nodup)
    (hp : ∀ i ∈ l, p i ∉ l) (x y : Qubits m)
    (hx : ∀ i ∈ l, x i = false) :
    act (sampleCells p s l h).unitary (ket x) y =
      if cellSupport p s l x y then
        ((Real.sqrt 2:ℂ)⁻¹)^((l.filter fun t => x (p t)).length) else 0 := by
  classical
  induction l generalizing x y with
  | nil =>
      have e : cellSupport p s [] x y ↔ y=x := by
        constructor
        · intro H; exact funext fun i => H.1 i (by simp)
        · rintro rfl; simp [cellSupport]
      simp [sampleCells,e,act_one,ket,PiLp.single_apply,eq_comm]
  | cons t ts ih =>
      have ht₀ := (List.nodup_cons.mp hn).1
      have ht₁ := (List.nodup_cons.mp hn).2
      have hps := (h t (by simp)).1
      have hpt := (h t (by simp)).2.1
      have hst := (h t (by simp)).2.2
      have htail (i : Fin m) (hi : i ∈ ts) : p i ≠ t ∧ p i ∉ ts :=
        miss_cons.mp (hp i (by simp [hi]))
      have next (b : Bool) :
          act (sampleCells p s ts (fun i hi => h i (List.mem_cons_of_mem _ hi))).unitary
            (ket (Function.update x t b)) y =
          if y t=b ∧ (∀ i ∉ t::ts, y i=x i) ∧
            (∀ i ∈ ts, x (p i)=false → y i= !x s) then
            ((Real.sqrt 2:ℂ)⁻¹)^((ts.filter fun i => x (p i)).length) else 0 := by
        have hxt (i : Fin m) (hi : i ∈ ts) : (Function.update x t b) i = false := by
          have H : i ≠ t := fun e => ht₀ (e ▸ hi)
          rw [Function.update_of_ne H]
          exact hx _ (by simp [hi])
        have E : ts.filter (fun i => (Function.update x t b) (p i)) =
            ts.filter (fun i => x (p i)) := by
          apply List.filter_congr
          intro i hi
          exact Function.update_of_ne (htail i hi).1 _ _
        rw [ih _ ht₁ (fun i hi => (htail i hi).2) _ _ hxt, E,
          cellSupport_cons p s t ts ht₀ hst (fun i hi => (htail i hi).1)]
        split_ifs <;> rfl
      rw [sampleCells,LayeredCircuit.seq_unitary,act_mul,sampleCell_ket _ _ _ _ _ _ _ (hx _ (by simp))]
      by_cases hf : x (p t) = true
      · have S : cellSupport p s (t::ts) x y ↔
            (∀ i ∉ t::ts, y i=x i) ∧ (∀ i ∈ ts, x (p i)=false → y i= !x s) := by
          rw [cellSupport]
          exact and_congr_right_iff.mpr (fun _ => by
            constructor
            · intro H i hi; exact H i (by simp [hi])
            · intro H i hi
              rcases List.mem_cons.mp hi with rfl|hi
              · simp [hf]
              · exact H i hi)
        simp only [hf,if_true,Fintype.sum_bool,act_add,act_smul,PiLp.add_apply,PiLp.smul_apply,
          smul_eq_mul,next,List.filter_cons,List.length_cons,pow_succ,S]
        exact weighted_bool_pair (y t) ((∀ i ∉ t::ts, y i=x i) ∧
          (∀ i ∈ ts, x (p i)=false → y i= !x s)) _ _
      · have hf' : x (p t) = false := Bool.eq_false_of_not_eq_true hf
        have S : cellSupport p s (t::ts) x y ↔
            y t = !x s ∧ (∀ i ∉ t::ts, y i=x i) ∧
              (∀ i ∈ ts, x (p i)=false → y i= !x s) := by
          constructor
          · intro H
            exact ⟨H.2 t (by simp) hf',H.1,fun i hi => H.2 i (by simp [hi])⟩
          · rintro ⟨Ht,H,H'⟩
            refine ⟨H,fun i hi => ?_⟩
            rcases List.mem_cons.mp hi with rfl|hi
            · exact fun _ => Ht
            · exact H' i hi
        simp [hf',next,S]

private theorem sampleCell_general {m : ℕ} (p s t : Fin m)
    (hps : p ≠ s) (hpt : p ≠ t) (hst : s ≠ t) (x : Qubits m) :
    act (sampleCell p s t hps hpt hst).unitary (ket x) =
      if x p then ∑ b : Bool, (QAlgorithms.hadamard b (x t)) • ket (Function.update x t b)
      else ket (Function.update x t (xor (x t) (!x s))) := by
  unfold sampleCell
  rw [LayeredCircuit.seq_unitary,act_mul,act_ctrlGate1_ket]
  by_cases hx : x p = true
  · simp only [hx,if_true,Fintype.sum_bool,act_add,act_smul,sampleCell_classical_part]
    have H (b : Bool) : Function.update (Function.update x t b) t
        (xor ((Function.update x t b) t)
          ((!((Function.update x t b) p)) && (!((Function.update x t b) s)))) =
        Function.update x t b := by
      simp [Function.update_of_ne hpt,Function.update_of_ne hst,hx]
    rw [H false,H true]
  · have H : x p = false := Bool.eq_false_of_not_eq_true hx
    have E : (∑ b : Bool, (if x p then hadamard b (x t) else
        if b = x t then 1 else 0) • ket (Function.update x t b)) = ket x := by
      cases hb : x t
      all_goals
        have hUpd : Function.update x t (x t) = x := Function.update_eq_self _ _
        rw [hb] at hUpd
        simp [H,hb,Fintype.sum_bool,hUpd]
    rw [E,sampleCell_classical_part]
    simp [H]

private theorem elementary_column {m : ℕ} (A : Circuit gates12 m) (x y : Qubits m) :
    act A.unitary (ket x) y = A.unitary y x := by
  classical
  change (∑ j, A.unitary y j * (ket x : EuclideanSpace ℂ _) j) = _
  simp [ket,mul_ite]

private theorem sampleCell_read_only {m : ℕ} (p s t : Fin m)
    (hps : p ≠ s) (hpt : p ≠ t) (hst : s ≠ t) (x y : Qubits m)
    (i : Fin m) (hi : i ≠ t) (hxy : y i ≠ x i) :
    (sampleCell p s t hps hpt hst).unitary y x = 0 := by
  classical
  change (sampleCell p s t hps hpt hst).toCircuit.unitary y x = 0
  rw [← elementary_column]
  change act (sampleCell p s t hps hpt hst).unitary (ket x) y = 0
  rw [sampleCell_general]
  have H (b : Bool) : y ≠ Function.update x t b := fun he => hxy (by
    simpa only [Function.update_of_ne hi] using congrFun he i)
  split_ifs
  · simp [Fintype.sum_bool,ket,PiLp.single_apply,H,Ne.symm (H false),Ne.symm (H true)]
  · simp [ket,PiLp.single_apply,H,Ne.symm (H (xor (x t) (!x s)))]

private theorem sampleCells_read_only {m : ℕ} (p : Fin m → Fin m) (s : Fin m)
    (l : List (Fin m)) (h : Allow p s l) (x y : Qubits m) (i : Fin m)
    (hi : i ∉ l) (hxy : y i ≠ x i) :
    (sampleCells p s l h).unitary y x = 0 := by
  classical
  induction l generalizing x y with
  | nil =>
      have He : y ≠ x := fun e => hxy (congrFun e i)
      simp [sampleCells,Matrix.one_apply,He]
  | cons t ts ih =>
      rw [sampleCells,LayeredCircuit.seq_unitary,Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro z _
      have h₀ := miss_cons.mp hi
      by_cases hz : y i = z i
      · rw [sampleCell_read_only _ _ _ _ _ _ _ _ i h₀.1 (by rwa [← hz]),mul_zero]
      · rw [ih _ z y h₀.2 hz,zero_mul]

private theorem hadamard_zero_cell {m : ℕ} (s : Fin m) (x : Qubits m) (hs : x s = false) :
    act (hadamardGate s).unitary (ket x) =
      ∑ b : Bool, ((Real.sqrt 2 : ℂ)⁻¹) • ket (Function.update x s b) := by
  classical
  have H (y : Qubits m) : (hadamardGate s).unitary y x =
    if ∀ i, i ≠ s → y i=x i then (Real.sqrt 2:ℂ)⁻¹ else 0 := by
    rw [hadamardGate,LayeredCircuit.single_unitary,hadamardApp,embedOp_gate1App_entry,hs]
    split_ifs
    · cases y s <;> simp [QAlgorithms.hadamard,Complex.ofReal_inv]
    · rfl
  ext y
  change act (hadamardGate s).toCircuit.unitary (ket x) y = _
  rw [elementary_column]
  change (hadamardGate s).unitary y x = _
  rw [H]
  have K (b : Bool) :
      (ket (Function.update x s b) : EuclideanSpace ℂ _) y =
        if y = Function.update x s b then 1 else 0 := by
    by_cases h : y = Function.update x s b <;> simp [ket,h,Ne.symm]
  simp only [Fintype.sum_bool,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,K]
  by_cases hh : ∀ i, i ≠ s → y i=x i
  · have Eqv (b : Bool) : y = Function.update x s b ↔ y s=b := by
      constructor
      · intro e
        simpa using congrFun e s
      · intro e
        funext i
        by_cases hi : i=s
        · subst i; simpa
        · rw [Function.update_of_ne hi,hh _ hi]
    simp only [Eqv,if_pos hh]
    cases y s <;> simp
  · have ne (b : Bool) : y ≠ Function.update x s b := by
      intro H'
      exact hh (fun i hi => by rw [H',Function.update_of_ne hi])
    simp only [if_neg hh,if_neg (ne _),mul_zero,add_zero]

private def signSupport {m : ℕ} (p : Fin m → Fin m) (s : Fin m)
    (l : List (Fin m)) (x y : Qubits m) : Prop :=
  (∀ i, i ≠ s → i ∉ l → y i=x i) ∧ (∀ t ∈ l, x (p t)=false → y t= !y s)

private theorem sign_support_update {m : ℕ} (p : Fin m → Fin m) (s : Fin m)
    (l : List (Fin m)) (h : Allow p s l) (hn : s ∉ l) (x y : Qubits m) (b : Bool) :
    cellSupport p s l (Function.update x s b) y ↔
      y s=b ∧ signSupport p s l x y := by
  constructor
  · intro H
    have Hs : y s=b := by simpa using H.1 s hn
    refine ⟨Hs,?_,?_⟩
    · intro i hi hj
      simpa only [Function.update_of_ne hi] using H.1 i hj
    · intro t ht hp
      have hh := H.2 t ht
      simpa only [Function.update_self,Hs,Function.update_of_ne (h t ht).1] using
        hh (by simpa only [Function.update_of_ne (h t ht).1] using hp)
  · rintro ⟨rfl,H⟩
    constructor
    · intro i hi
      by_cases hh : i=s
      · subst i; simp
      · simpa only [Function.update_of_ne hh] using H.1 i hh hi
    · intro t ht hp
      simpa only [Function.update_self] using
        H.2 t ht (by simpa only [Function.update_of_ne (h t ht).1] using hp)

private theorem signCells_column {m : ℕ} (p : Fin m → Fin m) (s : Fin m)
    (l : List (Fin m)) (h : Allow p s l) (hn : l.Nodup)
    (hp : ∀ i ∈ l, p i ∉ l) (hs : s ∉ l) (x y : Qubits m)
    (hx : ∀ i ∈ l, x i=false) (hxs : x s=false) :
    act ((hadamardGate s).seq (sampleCells p s l h)).unitary (ket x) y =
      if signSupport p s l x y then
        ((Real.sqrt 2:ℂ)⁻¹)^((l.filter fun t => x (p t)).length+1) else 0 := by
  classical
  have E (b : Bool) :
      act (sampleCells p s l h).unitary (ket (Function.update x s b)) y =
      if y s=b ∧ signSupport p s l x y then
        ((Real.sqrt 2:ℂ)⁻¹)^((l.filter fun t => x (p t)).length) else 0 := by
    have hs' (i : Fin m) (hi : i ∈ l) : (Function.update x s b) i = false := by
      rw [Function.update_of_ne (h i hi).2.2.symm]
      exact hx i hi
    have hf : l.filter (fun t => (Function.update x s b) (p t)) =
        l.filter (fun t => x (p t)) := by
      apply List.filter_congr
      intro i hi
      exact Function.update_of_ne (h i hi).1 _ _
    rw [sampleCells_column p s l h hn hp _ _ hs',sign_support_update p s l h hs,hf]
    split_ifs <;> rfl
  rw [LayeredCircuit.seq_unitary,act_mul,hadamard_zero_cell s x hxs]
  simp only [Fintype.sum_bool,act_add,act_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,E,pow_succ]
  by_cases H : signSupport p s l x y
  · cases h : y s <;> simp [h,H,mul_comm]
  · simp [H]

private theorem signCells_read_only {m : ℕ} (p : Fin m → Fin m) (s : Fin m)
    (l : List (Fin m)) (h : Allow p s l) (x y : Qubits m) (i : Fin m)
    (hi : i ∉ l) (his : i ≠ s) (hxy : y i ≠ x i) :
    ((hadamardGate s).seq (sampleCells p s l h)).unitary y x = 0 := by
  classical
  rw [LayeredCircuit.seq_unitary,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : y i = z i
  · rw [show (hadamardGate s).unitary z x = 0 by
      rw [hadamardGate,LayeredCircuit.single_unitary,hadamardApp,embedOp_gate1App_entry]
      exact if_neg (fun H => hxy (hz.trans (H i his))),mul_zero]
  · rw [sampleCells_read_only p s l h z y i hi hz,zero_mul]

theorem solution :
    ∃ c : ℕ, ∀ q D : ℕ, (∀ k : Fin D, 2 ≤ (q+(k.val+1).log2)/2+2 ∧
        (q+(k.val+1).log2)/2+2 ≤ q) → D ≤ 2^q →
      ∃ (a : ℕ) (U : Circuit gates12 (q+(q+a))),
        U.size+a ≤ c*(q+1)^2 ∧ qhtPreservesTag U ∧
        ∀ (k : Fin D) (y : Qubits (q+(q+a))),
          let w := (q+(k.val+1).log2)/2+2
          act U.unitary (qhtTagInput q a k) y =
            if ∃ z : Qubits q, y = Fin.append (natToBits q k) (Fin.append z (fun _ : Fin a => false)) ∧
                2^(q-1) ≤ bitsValue z+2^(w-1) ∧ bitsValue z < 2^(q-1)+2^(w-1) then
              (Real.sqrt ((2:ℝ)^w):ℂ)⁻¹ else 0 := by
  classical
  refine ⟨50,?_⟩
  intro q D hWidth hD
  by_cases hn : D=0
  · subst D
    refine ⟨0,[],by simp [Circuit.size],?_,fun k => Fin.elim0 k⟩
    intro x y he
    have H : x ≠ y := fun e => he (congrArg (fun z : Qubits _ => z ∘ Fin.castAddEmb (q+0)) e)
    simp [circuit_unitary_nil,Matrix.one_apply,H]
  have hq : 0 < q := by
    have h := (hWidth ⟨0,Nat.pos_of_ne_zero hn⟩).1
    have h' := (hWidth ⟨0,Nat.pos_of_ne_zero hn⟩).2
    omega
  have hq₂ : 2 ≤ q := (hWidth ⟨0,Nat.pos_of_ne_zero hn⟩).1.trans
    (hWidth ⟨0,Nat.pos_of_ne_zero hn⟩).2
  obtain ⟨ℓ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 from hq.ne')
  let q := ℓ+1
  let threshold (j : Fin ℓ) : ℕ := 2^(2*(q-j.succ.val-1)-q)-1
  have ht (j : Fin ℓ) : threshold j < 2^q := by
    have he : 2*(q-j.succ.val-1)-q ≤ q := by omega
    have H := Nat.pow_le_pow_right (by decide : 0 < 2) he
    have hp := Nat.two_pow_pos (2*(q-j.succ.val-1)-q)
    unfold threshold
    omega
  obtain ⟨B,hB,hBs,hBout⟩ := oscillator_centered_bucket_comparators q ℓ (by dsimp [q]; omega) threshold ht
  obtain ⟨U,out,hUs,hU⟩ := section5_boolCircuit_reversible_compile B hB
  obtain ⟨V,hVs,hVe,hVall⟩ := realize_rev_circuit U
  choose f hf using hVall
  have hf_inj := basis_map_inj V f hf
  let a := B.size
  let N := q+(q+a)
  let e := bookend q q a
  let s : Fin N := middle q q a 0
  let dst (j : Fin ℓ) : Fin N := middle q q a j.succ
  let l := List.ofFn dst
  let p (i : Fin N) : Fin N :=
    if h : i ∈ Set.range dst then e (out h.choose) else e ⟨0,by dsimp [q]; omega⟩
  have hDst : Function.Injective dst := by
    intro i j h
    apply Fin.ext
    have H := congrArg (fun t : Fin N => t.val) h
    simp [dst,middle] at H
    exact H
  have p_mem (j : Fin ℓ) : p (dst j) = e (out j) := by
    let H : dst j ∈ Set.range dst := ⟨j,rfl⟩
    unfold p
    rw [dif_pos H,hDst H.choose_spec]
  have s_not : s ∉ l := by
    intro hh
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hh
    have H := congrArg (fun t : Fin N => t.val) hj
    simp [dst,middle,s] at H
  have sel_in (j : Fin ℓ) : e (out j) ∈ Set.range e := ⟨_,rfl⟩
  have dst_out (j : Fin ℓ) : dst j ∉ Set.range e :=
    (bookend_outside q q a _).mpr ⟨j.succ,rfl⟩
  have sign_out : s ∉ Set.range e := (bookend_outside q q a _).mpr ⟨0,rfl⟩
  have cover (i : Fin N) : i ∉ Set.range e ↔ i=s ∨ i∈l := by
    constructor
    · intro hi
      obtain ⟨j,rfl⟩ := (bookend_outside q q a _).mp hi
      refine Fin.cases (Or.inl rfl) (fun u => Or.inr (List.mem_ofFn.mpr ⟨u,rfl⟩)) j
    · rintro (rfl|hi)
      · exact sign_out
      · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
        exact dst_out j
  have hl : l.Nodup := List.nodup_ofFn_ofInjective hDst
  have hAllow : Allow p s l := by
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    rw [p_mem]
    exact ⟨fun h => sign_out (h ▸ sel_in j),fun h => dst_out j (h ▸ sel_in j),
      fun h => s_not (h ▸ hi)⟩
  have hApart : ∀ i ∈ l, p i ∉ l := by
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    rw [p_mem]
    exact fun H => (cover _).mpr (Or.inr H) (sel_in j)
  let W := (hadamardGate s).seq (sampleCells p s l hAllow)
  let V' : Circuit gates12 N := V.map (Thm49Primitives.GateApp.mapWires e)
  let Vr : Circuit gates12 N := V'.reverse.map Thm49Primitives.GateApp.adj
  let A : Circuit gates12 N := (V'++W.toCircuit)++Vr
  let F (z : Qubits N) : Qubits N := fillOn e z (f (z ∘ e))
  have hF (z : Qubits N) : act V'.unitary (ket z) = ket (F z) :=
    basis_embed_action V e f hf z
  have hCoord (x y : Qubits N) :
      act A.unitary (ket x) y = act W.unitary (ket (F x)) (F y) :=
    conjugate_basis_entry V' W.toCircuit F hF x y
  have hF_mid (z : Qubits N) (j : Fin q) : F z (middle q q a j) = z (middle q q a j) :=
    embedded_basis_middle f z j
  have hF_spec (x y : Qubits N) :
      F x ∘ e = F y ∘ e ↔ x ∘ e = y ∘ e :=
    embedded_basis_spectators e f hf_inj x y
  have hW_spec (x y : Qubits N) (H : y ∘ e ≠ x ∘ e) :
      W.unitary y x = 0 := by
    have hxy : ∃ j, y (e j) ≠ x (e j) := by
      by_contra! h
      exact H (funext h)
    obtain ⟨j,hj⟩ := hxy
    have H' : ¬(e j = s ∨ e j ∈ l) := fun b => (cover _).mpr b ⟨j,rfl⟩
    exact signCells_read_only p s l hAllow x y _ (fun h => H' (Or.inr h)) (fun h => H' (Or.inl h)) hj
  refine ⟨a,A,?_,?_,?_⟩
  · have hA : A.size = V.size+(1+9*ℓ)+V.size := by
      have hw : W.size = 1+9*ℓ := by
        dsimp only [W]
        rw [LayeredCircuit.seq_size,hadamardGate_size,sampleCells_size]
        simp [l]
      have hW : W.toCircuit.size = W.size := rfl
      have hV' : V'.size=V.size := by simp [V',Circuit.size]
      have hv : Vr.size=V'.size := by simp [Vr,Circuit.size]
      have ha : A.size=V'.size+W.toCircuit.size+Vr.size := by simp [A,Circuit.size,Nat.add_assoc]
      rw [ha,hW,hw,hv,hV']
    have hv : V.size ≤ 15*B.size := by omega
    have ha : a ≤ (q+1)^2 := by dsimp [a,q] at hBs ⊢; nlinarith
    rw [hA]
    have ha' : 1+9*ℓ ≤ 10*(q+1)^2 := by dsimp [q]; nlinarith
    change V.size+(1+9*ℓ)+V.size+a ≤ 50*(q+1)^2
    omega
  · intro y x hxy
    have hspec : y ∘ e ≠ x ∘ e := by
      intro h
      apply hxy
      funext i
      change y (Fin.castAdd (q+a) i) = x (Fin.castAdd (q+a) i)
      simpa only [Function.comp_apply,e,bookend_left] using congrFun h (i.castAdd a)
    have HF : F y ∘ e ≠ F x ∘ e := fun h => hspec ((hF_spec y x).mp h)
    rw [← ket_coordinate A,hCoord]
    exact (ket_coordinate W.toCircuit _ _).trans (hW_spec _ _ HF)
  · intro k y
    let ktag := natToBits q k
    let x := Fin.append ktag (fun _ : Fin (q+a) => false)
    let w := (q+(k.val+1).log2)/2+2
    let zz : Qubits q := fun i => y (middle q q a i)
    have hw := hWidth k
    have hxt : ∀ i ∈ l, x i=false := by
      intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact Fin.append_right _ _ _
    have hxs : x s=false := Fin.append_right _ _ _
    have hFxt : ∀ i ∈ l, F x i=false := by
      intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      exact (hF_mid x j.succ).trans (hxt _ hi)
    have hFxS : F x s=false := (hF_mid x 0).trans hxs
    have hx_e : x ∘ e = Fin.append ktag (fun _ : Fin a => false) := bookend_clean ktag
    have hDeg : bitsValue ktag = k.val := by
      change bitsToNat (natToBits q k) = k.val
      rw [← bitsEquivFin_apply]
      simp only [natToBits,Equiv.apply_symm_apply]
      exact Nat.mod_eq_of_lt (k.isLt.trans_le hD)
    have hFlag (j : Fin ℓ) : F x (p (dst j)) = decide (q-w < j.succ.val) := by
      rw [p_mem]
      change fillOn e x (f (x ∘ e)) (e (out j)) = _
      rw [fillOn_inside,hx_e]
      obtain ⟨u,hu,ho⟩ := hU ktag
      have ev : f (Fin.append ktag (fun _ : Fin a => false)) = u := by
        have hK := hf (Fin.append ktag (fun _ : Fin a => false))
        rw [hVe,hu] at hK
        by_contra hn
        have HH := congrFun (congrArg (fun v : EuclideanSpace ℂ _ => v.ofLp) hK) u
        simp [ket,PiLp.single_apply,hn,Ne.symm hn] at HH
      rw [ev,ho,hBout,hDeg]
      rw [decide_eq_decide]
      have H := oscillator_bucket_free_threshold q j.succ.val k
      unfold threshold w
      exact (show 2^(2*(q-j.succ.val-1)-q)-1 ≤ k.val ↔
          2^(2*(q-j.succ.val-1)-q) ≤ k.val+1 by
        have := Nat.two_pow_pos (2*(q-j.succ.val-1)-q)
        omega).trans (H.symm.trans (by omega))
    have hCount : (l.filter fun t => F x (p t)).length+1 = w := by
      have H : (List.ofFn dst).filter (fun t => F x (p t)) =
          ((List.ofFn (fun j : Fin ℓ => j)).filter (fun j => decide (q-w ≤ j.val))).map dst := by
        have H' : List.ofFn dst = (List.ofFn (fun j : Fin ℓ => j)).map dst := by
          rw [List.map_ofFn]
          rfl
        rw [H', List.filter_map]
        congr 1
        apply List.filter_congr
        intro j _
        change F x (p (dst j)) = decide (q-w ≤ j.val)
        rw [hFlag,decide_eq_decide]
        simp only [Fin.val_succ]
        omega
      change ((List.ofFn dst).filter (fun t => F x (p t))).length+1 = w
      rw [H,List.length_map]
      let g (j : Fin ℓ) := decide (q-w ≤ j.val)
      have HH : (List.ofFn g).filter id =
          ((List.ofFn (fun j : Fin ℓ => j)).filter g).map g := by
        have E : List.ofFn g = (List.ofFn (fun j : Fin ℓ => j)).map g := by
          rw [List.map_ofFn]
          rfl
        rw [E,List.filter_map]
        rfl
      have HC := oscillator_bucket_suffix_count ℓ (q-w)
      change ((List.ofFn g).filter id).length = _ at HC
      rw [HH,List.length_map] at HC
      change ((List.ofFn (fun j : Fin ℓ => j)).filter g).length+1 = w
      rw [HC]
      dsimp [q] at hw ⊢
      omega
    change act A.unitary (ket x) y = _
    rw [hCoord,show W = (hadamardGate s).seq (sampleCells p s l hAllow) from rfl,
      signCells_column p s l hAllow hl hApart s_not _ _ hFxt hFxS,hCount,oscillator_sqrt2_pow]
    apply if_congr _ rfl rfl
    have hSpect : (∀ i, i ≠ s → i ∉ l → F y i = F x i) ↔ y ∘ e = x ∘ e := by
      rw [← hF_spec y x]
      constructor
      · intro H
        funext j
        have h : ¬(e j=s ∨ e j ∈ l) := fun h => (cover _).mpr h ⟨j,rfl⟩
        exact H _ (fun hs => h (Or.inl hs)) (fun hs => h (Or.inr hs))
      · intro H i hi hj
        have H' : i ∈ Set.range e := by
          by_contra hn
          exact (cover i).mp hn |>.elim hi hj
        obtain ⟨j,rfl⟩ := H'
        exact congrFun H j
    have hShape : (∀ t ∈ l, F x (p t)=false → F y t= !F y s) ↔
        (∀ i : Fin q, 0 < i.val → i.val ≤ q-w → zz i = !(zz 0)) := by
      constructor
      · intro H i hi hg
        revert hi hg
        refine Fin.cases (fun hi _ => False.elim (Nat.lt_irrefl _ hi)) (fun j _ hj => ?_) i
        have F' : F x (p (dst j)) = false := by
          rw [hFlag,decide_eq_false_iff_not]
          exact not_lt.mpr hj
        have HH := H (dst j) (List.mem_ofFn.mpr ⟨j,rfl⟩) F'
        simpa [dst,s,zz,hF_mid] using HH
      · intro H t ht hF'
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
        rw [hFlag,decide_eq_false_iff_not] at hF'
        have HH := H j.succ (by simp) (Nat.le_of_not_gt hF')
        simpa [dst,s,zz,hF_mid] using HH
    rw [signSupport,hSpect,hShape]
    have eqBucket := oscillator_prefix_iff_bucket q w (by dsimp [q]; omega)
      (show 1 ≤ w by have := hw.1; dsimp [w,q]; omega) hw.2 zz
    have H0 : (0 : Fin q) = ⟨0,by dsimp [q]; omega⟩ := Fin.ext rfl
    rw [← H0] at eqBucket
    rw [eqBucket]
    have hValue (v : Qubits q) (j : Fin q) :
        Fin.append ktag (Fin.append v (fun _ : Fin a => false)) (middle q q a j) = v j :=
      (Fin.append_right _ _ _).trans (Fin.append_left _ _ _)
    have hRestrict (v : Qubits q) : Fin.append ktag (Fin.append v (fun _ : Fin a => false)) ∘ e = x ∘ e := by
      funext j
      refine Fin.addCases (fun t => ?_) (fun t => ?_) j <;> simp [e,x,tail]
    constructor
    · rintro ⟨hwhole,hbucket⟩
      refine ⟨zz,?_,hbucket⟩
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j,rfl⟩ := hi
        exact congrFun (hwhole.trans (hRestrict zz).symm) j
      · obtain ⟨j,rfl⟩ := (bookend_outside q q a _).mp hi
        exact (hValue zz j).symm
    · rintro ⟨v,hv,hb⟩
      have H : zz=v := by
        funext j
        have HH := congrFun hv (middle q q a j)
        exact HH.trans (hValue v j)
      exact ⟨(congrArg (fun t : Qubits N => t ∘ e) hv).trans (hRestrict v),H.symm ▸ hb⟩
