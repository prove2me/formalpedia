-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.clean_boolean_compile
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T20:16:37.995348+00:00
-- url     : https://prove2.me/submissions/2ada623c-a332-44b8-a2cf-1bf0260d3a2a

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_26.hex_4c.Def_Section5Verified_Section5ReversibleBooleanCompiler
import Theorems.hex_99.hex_72.Thm_section5_boolean_gate_action
import Theorems.hex_c4.hex_b5.Thm_ConstOverheadCompile_Main_Supplement_reversible_to_cliffordT

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement.AppendixModels QuantumLTF.Membership
namespace CleanBooleanCompile
noncomputable section
abbrev BG := WitnessIsolation.AffineCollapse.Gate
variable {n m s : ℕ}

def wire (n m s : ℕ) : Fin (n+s) → Fin ((n+m)+s) :=
  Fin.addCases (fun i => Fin.castAdd s (Fin.castAdd m i)) (Fin.natAdd (n+m))
def outWire (n m s : ℕ) (i : Fin m) : Fin ((n+m)+s) :=
  Fin.castAdd s (Fin.natAdd n i)

theorem wire_val (n m s : ℕ) (i : Fin (n+s)) :
    (wire n m s i).val = if i.val < n then i.val else i.val+m := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [wire,show a.val < n from a.isLt]
  · simp [wire]; omega

theorem wire_injective (n m s : ℕ) : Function.Injective (wire n m s) := by
  intro a b hab
  have h := congrArg Fin.val hab
  rw [wire_val,wire_val] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem wire_ne_out (a : Fin (n+s)) (j : Fin m) :
    wire n m s a ≠ outWire n m s j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a
  · intro he
    have h := congrArg Fin.val he
    simp [wire,outWire] at h
    have := i.isLt
    omega
  · intro he
    have h := congrArg Fin.val he
    simp [wire,outWire] at h
    have := j.isLt
    omega

def memory (n m s : ℕ) (v : List Bool) (y : Qubits m) : Qubits ((n+m)+s) :=
  Fin.append (Fin.append (fun i : Fin n => v.getD i.val false) y)
    (fun j : Fin s => v.getD (n+j.val) false)

@[simp] theorem memory_wire (v : List Bool) (y : Qubits m) (i : Fin (n+s)) :
    memory n m s v y (wire n m s i) = v.getD i.val false := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [memory,wire,Fin.append]
@[simp] theorem memory_out (v : List Bool) (y : Qubits m) (j : Fin m) :
    memory n m s v y (outWire n m s j)=y j := by simp [memory,outWire,Fin.append]

theorem memory_ext (x z : Qubits ((n+m)+s))
    (hw : ∀ i : Fin (n+s), x (wire n m s i)=z (wire n m s i))
    (ho : ∀ j : Fin m, x (outWire n m s j)=z (outWire n m s j)) : x=z := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) a
    · simpa only [wire,Fin.addCases_left] using hw (Fin.castAdd s a)
    · exact ho b
  · simpa only [wire,Fin.addCases_right] using hw (Fin.natAdd n b)

theorem getD_append_old {v : List Bool} {i : ℕ} (hi : i < v.length) (b : Bool) :
    (v++[b]).getD i false=v.getD i false := by
  simp [List.getD,List.getElem?_append_left hi]

theorem memory_append (v : List Bool) (y : Qubits m) (k : ℕ) (hk : k < s)
    (hlen : v.length=n+k) (b : Bool) :
    Function.update (memory n m s v y) (wire n m s ⟨n+k,by omega⟩) b =
      memory n m s (v++[b]) y := by
  apply memory_ext
  · intro i
    by_cases hi : i.val=n+k
    · have h : i=(⟨n+k,by omega⟩ : Fin (n+s)) := Fin.ext hi
      rw [h]
      simp [Function.update_self,memory_wire,←hlen,List.getD]
    · have hne : wire n m s i ≠ wire n m s ⟨n+k,by omega⟩ :=
        fun h => hi (congrArg Fin.val (wire_injective n m s h))
      rw [Function.update_of_ne hne,memory_wire,memory_wire]
      by_cases hlt : i.val < v.length
      · exact (getD_append_old hlt b).symm
      · have hge : v.length+1  ≤  i.val := by omega
        simp [List.getD,List.getElem?_eq_none_iff.mpr (by omega : v.length  ≤  i.val),
          List.getElem?_eq_none_iff.mpr (by simp; omega : (v++[b]).length  ≤  i.val)]
  · intro j
    rw [Function.update_of_ne (Ne.symm (wire_ne_out _ j)),memory_out,memory_out]

theorem memory_update_out (v : List Bool) (y : Qubits m) (j : Fin m) (b : Bool) :
    Function.update (memory n m s v y) (outWire n m s j) b =
      memory n m s v (Function.update y j b) := by
  apply memory_ext
  · intro i
    rw [Function.update_of_ne (wire_ne_out i j),memory_wire,memory_wire]
  · intro i
    by_cases h : i=j
    · subst i; simp
    · have hh : outWire n m s i ≠ outWire n m s j := by
        intro he; apply h; apply Fin.ext
        have hv := congrArg Fin.val he
        simp [outWire] at hv
        omega
      rw [Function.update_of_ne hh,memory_out,memory_out,Function.update_of_ne h]

theorem act_mul {l : ℕ} (A B : Matrix (Qubits l) (Qubits l) ℂ)
    (v : EuclideanSpace ℂ (Qubits l)) :
    act (A*B) v = act A (act B v) := by
  apply WithLp.ofLp_injective
  exact (Matrix.mulVec_mulVec (WithLp.ofLp v) A B).symm

theorem act_append {l : ℕ} (a b : Circuit gatesRev l) (v : EuclideanSpace ℂ (Qubits l)) :
    act (a++b).unitary v = act b.unitary (act a.unitary v) := by
  rw [show (a++b).unitary=b.unitary*a.unitary by simp [Circuit.unitary,List.prod_append],act_mul]

theorem act_empty {l : ℕ} (v : EuclideanSpace ℂ (Qubits l)) :
    act (Circuit.unitary ([] : Circuit gatesRev l)) v=v := by
  apply WithLp.ofLp_injective
  simp [Circuit.unitary,act]

theorem bitflip_action {l : ℕ} (t : Fin l) (x : Qubits l) :
    act (Circuit.unitary ([section5_rev_not (section5_boolean_wire1 t)] : Circuit gatesRev l)) (ket x)=
      ket (Function.update x t (!x t)) := by
  apply WithLp.ofLp_injective
  funext z
  simp only [Circuit.unitary,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.prod_cons,List.prod_nil,mul_one,act,ket,WithLp.ofLp_toLp,
    Matrix.mulVec_single,one_mul]
  have hsingle (u : Qubits l) : WithLp.ofLp (EuclideanSpace.single u (1:ℂ)) = Pi.single u 1 := by
    funext i
    simp [EuclideanSpace.single_apply,Pi.single_apply]
  rw [hsingle,hsingle,Matrix.mulVec_single]
  simp [Pi.single_apply,Matrix.col_apply]
  change (if ∀ a : Fin l, a ∉ Set.range (fun _ : Fin 1 => t) → z a = x a then
    pauliX (z t) (x t) else 0) = if z=Function.update x t (!x t) then 1 else 0
  have hh : (∀ a : Fin l, a ≠ t → z a=x a) ∧ z t= !x t ↔ z=Function.update x t (!x t) := by
    constructor
    · rintro ⟨h1,h2⟩; funext a; by_cases ha : a=t <;> simp [ha,h1,h2]
    · rintro rfl; exact ⟨fun a ha => Function.update_of_ne ha _ _, by simp⟩
  have hp : pauliX (z t) (x t) = if z t= !x t then (1:ℂ) else 0 := by
    cases h1 : z t <;> cases h2 : x t <;> simp [pauliX,h1,h2]
  rw [hp]
  simp only [Set.range_const,Set.mem_singleton_iff]
  split_ifs with h1 h2 h3 <;> simp_all [hh]

theorem compileToggle {l : ℕ} (op : BoolOp) (a b t : Fin l) (hat : a≠t) (hbt : b≠t) :
    ∃ c : Circuit gatesRev l, c.size  ≤  3 ∧
      ∀ x : Qubits l, act c.unitary (ket x)=
        ket (Function.update x t (xor (x t) (section5_bool_value op (x a) (x b)))) := by
  refine ⟨section5_boolean_gate_circuit op a b t hat hbt,?_,?_⟩
  · cases op <;> simp [section5_boolean_gate_circuit,Circuit.size] <;> split <;> simp
  · exact section5_boolean_gate_action op a b t hat hbt

def evalGates (gs : List BG) (v : List Bool) : List Bool :=
  gs.foldl (fun a g => a++[g.value a]) v

theorem evalGates_length (gs : List BG) (v : List Bool) :
    (evalGates gs v).length=v.length+gs.length := by
  induction gs generalizing v with
  | nil => simp [evalGates]
  | cons g gs ih =>
    change (evalGates gs (v++[g.value v])).length=_
    rw [ih]
    simp
    omega

theorem gate_step (g : BG) (k : ℕ) (hk : k < s)
    (hvalid : ∀ j ∈ g.refs, j < n+k) :
    ∃ c : Circuit gatesRev ((n+m)+s), c.size  ≤  3 ∧
      ∀ (v : List Bool) (y : Qubits m), v.length=n+k →
        act c.unitary (ket (memory n m s v y))=ket (memory n m s (v++[g.value v]) y) ∧
        act c.unitary (ket (memory n m s (v++[g.value v]) y))=ket (memory n m s v y) := by
  let t := wire n m s ⟨n+k,by omega⟩
  have hzero (v : List Bool) (y : Qubits m) (hv : v.length=n+k) :
      memory n m s v y t=false := by
    simp [t,memory_wire,List.getD,List.getElem?_eq_none_iff.mpr (by omega : v.length  ≤  n+k)]
  -- Any toggle depending only on earlier wires is its own inverse.
  have finish (c : Circuit gatesRev ((n+m)+s)) (hc : c.size  ≤  3)
      (f : Qubits ((n+m)+s) → Bool)
      (he : ∀ x, act c.unitary (ket x)=ket (Function.update x t (xor (x t) (f x))))
      (hf : ∀ (v : List Bool) (y : Qubits m), v.length=n+k →
        f (memory n m s v y)=g.value v)
      (hinv : ∀ x b, f (Function.update x t b)=f x) :
      ∀ v y, v.length=n+k →
        act c.unitary (ket (memory n m s v y))=ket (memory n m s (v++[g.value v]) y) ∧
        act c.unitary (ket (memory n m s (v++[g.value v]) y))=ket (memory n m s v y) := by
    intro v y hv
    have H := memory_append v y k hk hv (g.value v)
    change Function.update (memory n m s v y) t (g.value v)=_ at H
    constructor
    · rw [he,hzero v y hv,hf v y hv]
      simpa using congrArg ket H
    · rw [← H,he,Function.update_self,hinv,hf v y hv,Bool.xor_self]
      congr 1
      rw [Function.update_idem]
      have hz := hzero v y hv
      rw [← hz]
      funext i
      by_cases hi : i=t <;> simp [hi]
  cases g with
  | const b =>
    cases b
    · refine ⟨[],by simp [Circuit.size],?_⟩
      apply finish [] (by simp [Circuit.size]) (fun _ => false)
      · intro x
        rw [act_empty,Bool.xor_false]
        congr 1
        funext i; by_cases hi : i=t <;> simp [hi]
      · intro v y hv; rfl
      · intro x b; rfl
    · let c : Circuit gatesRev ((n+m)+s) := [section5_rev_not (section5_boolean_wire1 t)]
      have hc : c.size  ≤  3 := by simp [c,Circuit.size]
      refine ⟨c,hc,?_⟩
      apply finish c hc (fun _ => true)
      · intro x
        simpa [c,Bool.xor_true] using bitflip_action t x
      · intro v y hv; rfl
      · intro x b; rfl
  | neg j =>
    have hj : j < n+k := hvalid j (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    let a := wire n m s ⟨j,by omega⟩
    have hat : a≠t := by
      intro he
      have hh := congrArg Fin.val (wire_injective n m s he)
      dsimp [a,t] at hh
      omega
    obtain ⟨c,hc,hce⟩ := compileToggle BoolOp.not a a t hat hat
    refine ⟨c,hc,?_⟩
    apply finish c hc (fun x => !(x a))
    · exact hce
    · intro v y hv
      simp [a,WitnessIsolation.AffineCollapse.Gate.value]
    · intro x b; simp [Function.update_of_ne hat]
  | conj j l =>
    have hj : j < n+k := hvalid j (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    have hl : l < n+k := hvalid l (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    let a := wire n m s ⟨j,by omega⟩
    let b := wire n m s ⟨l,by omega⟩
    have hat : a≠t := by
      intro he; have hh := congrArg Fin.val (wire_injective n m s he); dsimp [a,t] at hh; omega
    have hbt : b≠t := by
      intro he; have hh := congrArg Fin.val (wire_injective n m s he); dsimp [b,t] at hh; omega
    obtain ⟨c,hc,hce⟩ := compileToggle BoolOp.and a b t hat hbt
    refine ⟨c,hc,?_⟩
    apply finish c hc (fun x => x a && x b)
    · exact hce
    · intro v y hv; simp [a,b,WitnessIsolation.AffineCollapse.Gate.value]
    · intro x z; simp [Function.update_of_ne hat,Function.update_of_ne hbt]
  | disj j l =>
    have hj : j < n+k := hvalid j (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    have hl : l < n+k := hvalid l (by simp [WitnessIsolation.AffineCollapse.Gate.refs])
    let a := wire n m s ⟨j,by omega⟩
    let b := wire n m s ⟨l,by omega⟩
    have hat : a≠t := by
      intro he; have hh := congrArg Fin.val (wire_injective n m s he); dsimp [a,t] at hh; omega
    have hbt : b≠t := by
      intro he; have hh := congrArg Fin.val (wire_injective n m s he); dsimp [b,t] at hh; omega
    obtain ⟨c,hc,hce⟩ := compileToggle BoolOp.or a b t hat hbt
    refine ⟨c,hc,?_⟩
    apply finish c hc (fun x => x a || x b)
    · exact hce
    · intro v y hv; simp [a,b,WitnessIsolation.AffineCollapse.Gate.value]
    · intro x z; simp [Function.update_of_ne hat,Function.update_of_ne hbt]

theorem gate_list (gs : List BG) (k : ℕ) (hspace : k+gs.length  ≤  s)
    (hvalid : ∀ i g, gs[i]?=some g → ∀ j∈g.refs, j < n+k+i) :
    ∃ f b : Circuit gatesRev ((n+m)+s), f.size  ≤  3*gs.length ∧ b.size  ≤  3*gs.length ∧
      ∀ (v : List Bool) (y : Qubits m), v.length=n+k →
        act f.unitary (ket (memory n m s v y))=ket (memory n m s (evalGates gs v) y) ∧
        act b.unitary (ket (memory n m s (evalGates gs v) y))=ket (memory n m s v y) := by
  induction gs generalizing k with
  | nil => exact ⟨[],[],by simp [Circuit.size],by simp [Circuit.size],fun v y hv => by
      simp [evalGates,act_empty]⟩
  | cons g gs ih =>
    obtain ⟨c,hc,he⟩ := gate_step (n:=n) (m:=m) (s:=s) g k (by simp at hspace; omega)
      (fun j hj => by simpa using hvalid 0 g (by simp) j hj)
    obtain ⟨f,b,hf,hb,hrec⟩ := ih (k+1) (by simp at hspace; omega) (by
      intro i g hg j hj
      have h := hvalid (i+1) g (by simpa using hg) j hj
      omega)
    refine ⟨c++f,b++c,?_,?_,?_⟩
    · simp only [Circuit.size,List.length_append,List.length_cons] at *; omega
    · simp only [Circuit.size,List.length_append,List.length_cons] at *; omega
    · intro v y hv
      have hv' : (v++[g.value v]).length=n+(k+1) := by simp [hv]; omega
      obtain ⟨h1,h2⟩ := he v y hv
      obtain ⟨h3,h4⟩ := hrec (v++[g.value v]) y hv'
      constructor
      · rw [act_append,h1,h3]; rfl
      · change act (b++c).unitary (ket (memory n m s (evalGates gs (v++[g.value v])) y))=_
        rw [act_append,h4,h2]

theorem copy_list (outs : Fin m → Nat) (hout : ∀ j, outs j < n+s)
    (js : List (Fin m)) (hnd : js.Nodup) :
    ∃ c : Circuit gatesRev ((n+m)+s), c.size  ≤  js.length ∧
      ∀ (v : List Bool) (y : Qubits m),
        act c.unitary (ket (memory n m s v y))=
          ket (memory n m s v (fun j => if j∈js then xor (y j) (v.getD (outs j) false) else y j)) := by
  classical
  induction js with
  | nil => exact ⟨[],by simp [Circuit.size],fun v y => by simp [act_empty]⟩
  | cons j js ih =>
    have hj : j∉js := (List.nodup_cons.mp hnd).1
    let a := wire n m s ⟨outs j,hout j⟩
    let t := outWire n m s j
    have hat : a≠t := wire_ne_out _ _
    let c1 := section5_boolean_gate_circuit BoolOp.and a a t hat hat
    have hsize : c1.size=1 := by simp [c1,section5_boolean_gate_circuit,Circuit.size]
    obtain ⟨c2,hc2,he⟩ := ih (List.nodup_cons.mp hnd).2
    refine ⟨c1++c2,?_,?_⟩
    · simp only [Circuit.size,List.length_append,List.length_cons] at *
      omega
    · intro v y
      rw [act_append,section5_boolean_gate_action]
      simp only [section5_bool_value,Bool.and_self]
      rw [show t=outWire n m s j by rfl,show a=wire n m s ⟨outs j,hout j⟩ by rfl,memory_out,memory_wire,memory_update_out,he]
      congr 2
      funext i
      by_cases hij : i=j
      · subst i; simp [hj]
      · simp [hij,Function.update_of_ne hij]

theorem input_memory (x : Qubits n) (y : Qubits m) :
    inputState (Fin.append x y) s=ket (memory n m s (List.ofFn x) y) := by
  unfold inputState
  congr 1
  apply memory_ext
  · intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp [wire,memory,Fin.append,List.getD]
    · have h : (List.ofFn x).length  ≤  n+b.val := by simp
      simp [wire,memory,Fin.append,List.getD,List.getElem?_eq_none_iff.mpr h]
  · intro j; simp [outWire,memory,Fin.append]

theorem clean_compile {n m : ℕ} (c : ConstOverheadCompile.Main.Supplement.AppendixModels.BoolCircuit n m) :
    ∃ U : Circuit CliffordT ((n+m)+c.size), U.size  ≤  33*(6*c.size+m) ∧
      ∀ x : Qubits n,
        act U.unitary (inputState (Fin.append x (fun _ : Fin m => false)) c.size)=
          inputState (Fin.append x (c.eval x)) c.size := by
  let s := c.size
  have hs : c.gates.length=s := rfl
  obtain ⟨f,b,hf,hb,hfb⟩ := gate_list (n:=n) (m:=m) (s:=s) c.gates 0 (by simp [hs]) (by
    intro i g hg j hj; simpa using c.valid i g hg j hj)
  obtain ⟨r,hr,hre⟩ := copy_list (n:=n) (m:=m) (s:=s) c.outputs c.outputs_valid (List.finRange m)
    (List.nodup_finRange m)
  obtain ⟨U,hU,hUe⟩ := ConstOverheadCompile.Main.Supplement.reversible_to_cliffordT (f++r++b)
  refine ⟨U,?_,?_⟩
  · apply hU.trans
    apply Nat.mul_le_mul_left
    simp only [Circuit.size,List.length_append] at *
    have hlen : (List.finRange m).length=m := by simp
    omega
  · intro x
    let v := List.ofFn x
    let z : Qubits m := fun _ => false
    have hv : v.length=n+0 := by simp [v]
    have heval : (fun j : Fin m => (evalGates c.gates v).getD (c.outputs j) false)=c.eval x := rfl
    rw [hUe,input_memory,input_memory,act_append,act_append,(hfb v z hv).1,hre]
    have he : (fun j : Fin m => if j∈List.finRange m then xor (z j) ((evalGates c.gates v).getD (c.outputs j) false) else z j)=c.eval x := by
      funext j
      simp [z]
      exact congrFun heval j
    rw [he,(hfb v (c.eval x) hv).2]

end
end CleanBooleanCompile

theorem solution {n m : ℕ} (c : ConstOverheadCompile.Main.Supplement.AppendixModels.BoolCircuit n m) :
    ∃ U : Circuit CliffordT ((n+m)+c.size), U.size   ≤   33*(6*c.size+m) ∧
      ∀ x : Qubits n,
        act U.unitary (inputState (Fin.append x (fun _ : Fin m => false)) c.size) =
          inputState (Fin.append x (c.eval x)) c.size :=
  CleanBooleanCompile.clean_compile c
