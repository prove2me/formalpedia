-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.four_factorial_sampler
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-08T03:57:34.250791+00:00
-- url     : https://prove2.me/submissions/01a76ede-5987-4b64-9dde-49748b2108f3

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
import Theorems.hex_c1.hex_c1.Thm_ConstOverheadCompile_Main_Supplement_lemma_19
import Theorems.hex_b8.hex_16.Thm_ConstOverheadCompile_Main_Supplement_four_factorial_probability
set_option autoImplicit false

open WitnessIsolation.AffineCollapse
namespace ParityCircuitProof
inductive Formula (k : Nat) where
  | var : Fin k → Formula k
  | lit : Bool → Formula k
  | neg : Formula k → Formula k
  | and : Formula k → Formula k → Formula k
  | or : Formula k → Formula k → Formula k

namespace Formula
def cost {k : Nat} : Formula k → Nat
  | var _ => 0
  | lit _ => 1
  | neg a => a.cost+1
  | and a b => a.cost+b.cost+1
  | or a b => a.cost+b.cost+1

def eval {k : Nat} (x : Bits k) : Formula k → Bool
  | var j => x j
  | lit b => b
  | neg a => !(eval x a)
  | and a b => eval x a && eval x b
  | or a b => eval x a || eval x b
end Formula
variable {n : Nat}

def values {m : Nat} (c : Circuit n m) (x : Bits n) : List Bool :=
  c.gates.foldl (fun a g => a ++ [g.value a]) (List.ofFn x)

theorem len_fold (gs : List Gate) (xs : List Bool) :
    (gs.foldl (fun a g => a ++ [g.value a]) xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp
    omega

theorem values_length {m : Nat} (c : Circuit n m) (x : Bits n) :
    (values c x).length = n + c.gates.length := by
  simp [values, len_fold]

def blank {m : Nat} (c : Circuit n m) : Circuit n 0 where
  gates := c.gates
  valid := c.valid
  outputs := Fin.elim0
  outputs_valid := by intro i; exact Fin.elim0 i

def push (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) : Circuit n 0 where
  gates := c.gates ++ [g]
  valid := by
    intro i z hz j hj
    by_cases hi : i < c.gates.length
    · rw [List.getElem?_append_left hi] at hz
      exact c.valid i z hz j hj
    · have hi' : i = c.gates.length := by
        obtain ⟨he, _⟩ := List.getElem?_eq_some_iff.mp hz
        simp at he
        omega
      subst i
      simp at hz
      subst z
      exact hg j hj
  outputs := Fin.elim0
  outputs_valid := by intro i; exact Fin.elim0 i

theorem values_push (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n) :
    values (push c g hg) x = values c x ++ [g.value (values c x)] := by
  simp [values, push, List.foldl_append]

theorem push_old (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n)
    (i : Nat) (hi : i < n + c.gates.length) :
    (values (push c g hg) x).getD i false = (values c x).getD i false := by
  rw [values_push]
  have h : i < (values c x).length := by rw [values_length]; exact hi
  simp [List.getD, List.getElem?_append_left h]

theorem push_new (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n) :
    (values (push c g hg) x).getD (n + c.gates.length) false = g.value (values c x) := by
  rw [values_push, ← values_length c x]
  simp [List.getD]

theorem push_len (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) :
    (push c g hg).gates.length = c.gates.length + 1 := by
  simp [push]



theorem extend_formula {k : Nat} (c : Circuit n 0) (w : Fin k → Nat)
    (hw : ∀ j, w j < n+c.gates.length) (f : Formula k) :
    ∃ (d : Circuit n 0) (out : Nat), out < n+d.gates.length ∧
      d.gates.length = c.gates.length+f.cost ∧
      (∀ x : Bits n, ∀ j < n+c.gates.length,
        (values d x).getD j false = (values c x).getD j false) ∧
      ∀ x : Bits n, (values d x).getD out false =
        f.eval (fun j => (values c x).getD (w j) false) := by
  induction f generalizing c with
  | var j =>
    exact ⟨c,w j,hw j,by simp [Formula.cost],fun _ _ _ => rfl,fun _ => rfl⟩
  | lit b =>
    let d := push c (.const b) (by simp [Gate.refs])
    have hd : d.gates.length = c.gates.length+1 := push_len _ _ _
    exact ⟨d,n+c.gates.length,by omega,hd,
      fun x j hj => push_old _ _ _ x j hj,fun x => push_new _ _ _ x⟩
  | neg a ih =>
    obtain ⟨d,b,hb,hd,hold,heval⟩ := ih c hw
    let e := push d (.neg b) (by simp [Gate.refs]; exact hb)
    have hlen : e.gates.length = d.gates.length+1 := push_len _ _ _
    refine ⟨e,n+d.gates.length,by omega,by simp [Formula.cost]; omega,?_,?_⟩
    · intro x j hj
      rw [push_old d (.neg b) _ x j (by omega),hold x j hj]
    · intro x
      rw [push_new d (.neg b) _ x]
      change (!(values d x).getD b false) = (!(a.eval _))
      rw [heval]
  | and a b iha ihb =>
    obtain ⟨c1,wa,ha,h1,old1,ev1⟩ := iha c hw
    obtain ⟨c2,wb,hb,h2,old2,ev2⟩ := ihb c1 (fun j => by have := hw j; omega)
    let d := push c2 (.conj wa wb) (by simp [Gate.refs]; omega)
    have hd : d.gates.length = c2.gates.length+1 := push_len _ _ _
    refine ⟨d,n+c2.gates.length,by omega,by simp [Formula.cost]; omega,?_,?_⟩
    · intro x j hj
      rw [push_old c2 (.conj wa wb) _ x j (by omega), old2 x j (by omega),old1 x j hj]
    · intro x
      rw [push_new c2 (.conj wa wb) _ x]
      change ((values c2 x).getD wa false && (values c2 x).getD wb false) =
        (a.eval _ && b.eval _)
      rw [old2 x wa ha,ev1,ev2]
      congr 1
      congr 1
      funext j
      exact old1 x (w j) (hw j)
  | or a b iha ihb =>
    obtain ⟨c1,wa,ha,h1,old1,ev1⟩ := iha c hw
    obtain ⟨c2,wb,hb,h2,old2,ev2⟩ := ihb c1 (fun j => by have := hw j; omega)
    let d := push c2 (.disj wa wb) (by simp [Gate.refs]; omega)
    have hd : d.gates.length = c2.gates.length+1 := push_len _ _ _
    refine ⟨d,n+c2.gates.length,by omega,by simp [Formula.cost]; omega,?_,?_⟩
    · intro x j hj
      rw [push_old c2 (.disj wa wb) _ x j (by omega),old2 x j (by omega), old1 x j hj]
    · intro x
      rw [push_new c2 (.disj wa wb) _ x]
      change ((values c2 x).getD wa false || (values c2 x).getD wb false) =
        (a.eval _ || b.eval _)
      rw [old2 x wa ha,ev1,ev2]
      congr 1
      congr 1
      funext j
      exact old1 x (w j) (hw j)

theorem extend_formulas {k : Nat} (c : Circuit n 0) (w : Fin k → Nat)
    (hw : ∀ j, w j < n+c.gates.length) (fs : List (Formula k)) :
    ∃ (d : Circuit n 0) (outs : List Nat), outs.length = fs.length ∧
      (∀ j ∈ outs, j < n+d.gates.length) ∧
      d.gates.length = c.gates.length+(fs.map Formula.cost).sum ∧
      (∀ x : Bits n, ∀ j < n+c.gates.length,
        (values d x).getD j false = (values c x).getD j false) ∧
      ∀ x : Bits n, outs.map (fun j => (values d x).getD j false) =
        fs.map (Formula.eval (fun j => (values c x).getD (w j) false)) := by
  induction fs generalizing c with
  | nil => exact ⟨c,[],rfl,by simp,by simp,fun _ _ _ => rfl,fun _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨c1,wa,ha,h1,old1,ev1⟩ := extend_formula c w hw f
    obtain ⟨d,outs,hlen,hout,h2,old2,ev2⟩ := ih c1 (fun j => by have := hw j; omega)
    refine ⟨d,wa::outs,by simp [hlen],?_,by simp only [List.map_cons,List.sum_cons]; omega,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · exact hout j hj
    · intro x j hj
      rw [old2 x j (by omega),old1 x j hj]
    · intro x
      simp only [List.map_cons]
      rw [old2 x wa ha,ev1,ev2]
      have he : (fun j => (values c1 x).getD (w j) false) = (fun j => (values c x).getD (w j) false) := by
        funext j; exact old1 x (w j) (hw j)
      rw [he]

theorem compile_formulas {k m : Nat} (c : Circuit n k) (fs : Fin m → Formula k) :
    ∃ d : Circuit n m, d.size   ≤   c.size+((List.ofFn fs).map Formula.cost).sum ∧
      ∀ x : Bits n, ∀ j : Fin m, d.eval x j = (fs j).eval (c.eval x) := by
  obtain ⟨d,outs,hlen,hout,hs,_,heval⟩ :=
    extend_formulas (blank c) c.outputs c.outputs_valid (List.ofFn fs)
  have hlen' : outs.length = m := by simpa using hlen
  let out (j : Fin m) : Nat := outs[j.val]'(by omega)
  let d' : Circuit n m := ⟨d.gates,d.valid,out,fun j => hout _ (List.getElem_mem ..)⟩
  refine ⟨d',?_,?_⟩
  · change d.gates.length   ≤   c.gates.length+_
    simpa [blank] using Nat.le_of_eq hs
  · intro x j
    have h := congrArg (fun l : List Bool => l.getD j.val false) (heval x)
    have hj : j.val < outs.length := by omega
    simp [List.getD,hj,j.isLt] at h
    exact h

end ParityCircuitProof

open WitnessIsolation.AffineCollapse
namespace ParityCircuitProof
variable {n k m : Nat}
def Gate.mapRefs (f : Nat → Nat) : Gate → Gate
  | .const b => .const b
  | .neg i => .neg (f i)
  | .conj i j => .conj (f i) (f j)
  | .disj i j => .disj (f i) (f j)

theorem mapped_refs (f : Nat → Nat) (g : Gate) :
    (Gate.mapRefs f g).refs = g.refs.map f := by
  cases g <;> rfl

theorem mapped_value (f : Nat → Nat) (g : Gate) (a b : List Bool)
    (h : ∀ j ∈ g.refs, a.getD (f j) false = b.getD j false) :
    (Gate.mapRefs f g).value a = g.value b := by
  cases g <;> simp_all [Gate.mapRefs, Gate.refs, Gate.value]

def rewire (c : Circuit n k) (j : Nat) : Nat :=
  if hj : j < k then c.outputs ⟨j,hj⟩ else n+c.gates.length+(j-k)

theorem rewire_bound (c : Circuit n k) (i j : Nat) (h : j < k+i) :
    rewire c j < n+c.gates.length+i := by
  unfold rewire
  split
  · have := c.outputs_valid ⟨j,‹j < k›⟩
    omega
  · omega

def compose (c : Circuit n k) (d : Circuit k m) : Circuit n m where
  gates := c.gates ++ d.gates.map (Gate.mapRefs (rewire c))
  valid := by
    intro i g hg j hj
    by_cases hi : i < c.gates.length
    · rw [List.getElem?_append_left hi] at hg
      exact c.valid i g hg j hj
    · rw [List.getElem?_append_right (by omega),List.getElem?_map] at hg
      cases hd : d.gates[i-c.gates.length]? with
      | none => simp [hd] at hg
      | some a =>
        simp only [hd,Option.map_some,Option.some.injEq] at hg
        subst g
        rw [mapped_refs] at hj
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
        have h := rewire_bound c (i-c.gates.length) p (d.valid _ _ hd p hp)
        omega
  outputs := fun j => rewire c (d.outputs j)
  outputs_valid := by
    intro i
    have h := rewire_bound c d.gates.length (d.outputs i) (d.outputs_valid i)
    simpa [Nat.add_assoc] using h

theorem compose_size (c : Circuit n k) (d : Circuit k m) :
    (compose c d).size = c.size+d.size := by simp [compose,Circuit.size]


theorem fold_mapped (f : Nat → Nat) (gs : List Gate) (a b : List Bool)
    (hstart : ∀ j < b.length, a.getD (f j) false = b.getD j false)
    (hbound : ∀ j < b.length, f j < a.length)
    (hmap : ∀ i, f (b.length+i) = a.length+i)
    (hvalid : ∀ i g, gs[i]? = some g → ∀ j ∈ g.refs, j < b.length+i) :
    ∀ j < b.length+gs.length,
      ((gs.map (Gate.mapRefs f)).foldl (fun a g => a ++ [g.value a]) a).getD (f j) false =
        (gs.foldl (fun b g => b ++ [g.value b]) b).getD j false := by
  induction gs generalizing a b with
  | nil => simpa using hstart
  | cons g gs ih =>
    have hval : (Gate.mapRefs f g).value a = g.value b := by
      apply mapped_value
      intro j hj
      exact hstart j (by simpa using hvalid 0 g (by simp) j hj)
    let a' := a ++ [(Gate.mapRefs f g).value a]
    let b' := b ++ [g.value b]
    have ha' : a'.length = a.length+1 := by simp [a']
    have hb' : b'.length = b.length+1 := by simp [b']
    have hstart' : ∀ j < b'.length, a'.getD (f j) false = b'.getD j false := by
      intro j hj
      by_cases hj' : j < b.length
      · have hf := hbound j hj'
        simp only [a',b',List.getD,List.getElem?_append_left hf,List.getElem?_append_left hj']
        exact hstart j hj'
      · have heq : j = b.length := by omega
        subst j
        have hf := hmap 0
        simp only [Nat.add_zero] at hf
        simp [a',b',hf,List.getD,hval]
    have hbound' : ∀ j < b'.length, f j < a'.length := by
      intro j hj
      by_cases hj' : j < b.length
      · have := hbound j hj'
        omega
      · have heq : j = b.length := by omega
        subst j
        have hf := hmap 0
        simp only [Nat.add_zero] at hf
        omega
    have hmap' : ∀ i, f (b'.length+i) = a'.length+i := by
      intro i
      rw [ha',hb',Nat.add_assoc,Nat.add_assoc,hmap]
    have hvalid' : ∀ i z, gs[i]? = some z → ∀ j ∈ z.refs, j < b'.length+i := by
      intro i z hz j hj
      have h := hvalid (i+1) z (by simpa using hz) j hj
      omega
    intro j hj
    have hj' : j < b'.length+gs.length := by simp only [List.length_cons] at hj; omega
    exact ih a' b' hstart' hbound' hmap' hvalid' j hj'

theorem compose_eval (c : Circuit n k) (d : Circuit k m) (x : Bits n) :
    (compose c d).eval x = d.eval (c.eval x) := by
  funext j
  let a := values c x
  let b := List.ofFn (c.eval x)
  have ha : a.length = n+c.gates.length := values_length c x
  have hb : b.length = k := by simp [b]
  have hstart : ∀ j < b.length, a.getD (rewire c j) false = b.getD j false := by
    intro j hj
    have hk : j < k := by omega
    simp [rewire,hk,b,List.getD, Circuit.eval, a, values]
  have hbound : ∀ j < b.length, rewire c j < a.length := by
    intro j hj
    have hk : j < k := by omega
    rw [ha]
    exact rewire_bound c 0 j (by omega)
  have hmap : ∀ i, rewire c (b.length+i) = a.length+i := by
    intro i
    rw [ha,hb]
    unfold rewire
    split <;> omega
  have hvalid : ∀ i g, d.gates[i]? = some g → ∀ j ∈ g.refs, j < b.length+i := by
    rw [hb]
    exact d.valid
  have he := fold_mapped (rewire c) d.gates a b hstart hbound hmap hvalid (d.outputs j)
    (by rw [hb]; exact d.outputs_valid j)
  simpa only [Circuit.eval, compose, List.foldl_append, a,b,values] using he

end ParityCircuitProof


open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
open scoped BigOperators

namespace ParityCircuitProof
noncomputable section

def inputCircuit (n : ℕ) : Circuit n n where
  gates := []
  valid := by simp
  outputs := fun j => j.val
  outputs_valid := by simp

theorem input_eval (n : ℕ) (x : Bits n) : (inputCircuit n).eval x = x := by
  funext i
  simp [inputCircuit,Circuit.eval,List.getD,i.isLt]


end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse
namespace ParityCircuitProof
variable {n k m : Nat}

def wireCircuit (f : Fin m → Fin n) : Circuit n m where
  gates := []
  valid := by simp
  outputs := fun j => (f j).val
  outputs_valid := by intro j; simpa using (f j).isLt

@[simp] theorem wire_size (f : Fin m → Fin n) : (wireCircuit f).size = 0 := rfl
@[simp] theorem wire_eval (f : Fin m → Fin n) (x : Bits n) :
    (wireCircuit f).eval x = x ∘ f := by
  funext j
  simp [wireCircuit,Circuit.eval,List.getD]

def pairBits (x : Bits n) (y : Bits m) : Bits (n+m) := Fin.addCases x y

@[simp] theorem pair_left (x : Bits n) (y : Bits m) (i : Fin n) :
    pairBits x y (Fin.castAdd m i) = x i := by simp [pairBits]
@[simp] theorem pair_right (x : Bits n) (y : Bits m) (i : Fin m) :
    pairBits x y (Fin.natAdd n i) = y i := by simp [pairBits]

def retainInput (c : Circuit n m) : Circuit n (n+m) where
  gates := c.gates
  valid := c.valid
  outputs := Fin.addCases (fun i => i.val) c.outputs
  outputs_valid := by
    intro j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simp only [Fin.addCases_left]; have := a.isLt; omega
    · simpa using c.outputs_valid b

@[simp] theorem retain_size (c : Circuit n m) : (retainInput c).size = c.size := rfl

theorem input_values (c : Circuit n m) (x : Bits n) (j : Fin n) :
    (values c x).getD j.val false = x j := by
  have h (gs : List Gate) (a : List Bool) (i : Nat) (hi : i < a.length) :
      (gs.foldl (fun a g => a ++ [g.value a]) a).getD i false = a.getD i false := by
    induction gs generalizing a with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.foldl_cons]
      rw [ih _ (by simp; omega)]
      simp [List.getD,List.getElem?_append_left hi]
  unfold values
  rw [h _ _ _ (by simpa using j.isLt)]
  simp [List.getD]

@[simp] theorem retain_eval (c : Circuit n m) (x : Bits n) :
    (retainInput c).eval x = pairBits x (c.eval x) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · rw [pair_left]
    simpa [retainInput,Circuit.eval,values] using input_values c x a
  · rw [pair_right]
    simp [retainInput,Circuit.eval]

def parallel (c : Circuit n k) (d : Circuit n m) : Circuit n (k+m) :=
  compose (retainInput c) (compose (retainInput (compose (wireCircuit (Fin.castAdd k)) d))
    (wireCircuit (Fin.addCases (fun i => Fin.castAdd m (Fin.natAdd n i)) (Fin.natAdd (n+k)))))

@[simp] theorem parallel_size (c : Circuit n k) (d : Circuit n m) :
    (parallel c d).size = c.size+d.size := by simp [parallel,compose_size]

@[simp] theorem parallel_eval (c : Circuit n k) (d : Circuit n m) (x : Bits n) :
    (parallel c d).eval x = pairBits (c.eval x) (d.eval x) := by
  simp only [parallel,compose_eval,retain_eval,wire_eval]
  have h : pairBits x (c.eval x) ∘ Fin.castAdd k = x := by funext i; simp [Function.comp_def]
  rw [h]
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp [Function.comp_def,Fin.addCases_left,Fin.addCases_right]

end ParityCircuitProof

open WitnessIsolation.AffineCollapse ParityCircuitProof
namespace GapTreeProof
variable {n : Nat}

def bit (b : Bool) : Nat := if b then 1 else 0
def wordVal : List Bool → Nat
  | [] => 0
  | a::as => bit a + 2*wordVal as

def evalWord (x : Bits n) (as : List (Formula n)) : Nat :=
  wordVal (as.map (Formula.eval x))

def xorF (a b : Formula n) : Formula n := .and (.or a b) (.neg (.and a b))
def carryF (a b c : Formula n) : Formula n := .or (.and a b) (.and (.or a b) c)
def sumF (a b c : Formula n) : Formula n := xorF (xorF a b) c

theorem xorF_eval (a b : Formula n) (x : Bits n) :
    (xorF a b).eval x = (a.eval x ^^ b.eval x) := by
  cases ha : a.eval x <;> cases hb : b.eval x <;> simp [xorF,Formula.eval,ha,hb]
theorem carryF_eval (a b c : Formula n) (x : Bits n) :
    (carryF a b c).eval x = ((a.eval x && b.eval x) || ((a.eval x || b.eval x) && c.eval x)) := rfl
theorem sumF_eval (a b c : Formula n) (x : Bits n) :
    (sumF a b c).eval x = (a.eval x ^^ b.eval x ^^ c.eval x) := by simp [sumF,xorF_eval]

theorem bit_arith (a b c : Bool) :
    bit (a ^^ b ^^ c) + 2*bit ((a&&b)||((a||b)&&c)) = bit a+bit b+bit c := by
  cases a <;> cases b <;> cases c <;> decide

def ripple : List (Formula n) → List (Formula n) → Formula n → List (Formula n) × Formula n
  | a::as,b::bs,c =>
    let r := ripple as bs (carryF a b c)
    (sumF a b c :: r.1,r.2)
  | _,_,c => ([],c)

theorem ripple_length (as bs : List (Formula n)) (c : Formula n) (h : as.length=bs.length) :
    (ripple as bs c).1.length=as.length := by
  induction as generalizing bs c with
  | nil => simp [ripple]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs => simp only [List.length_cons,Nat.succ.injEq] at h; simp [ripple,ih _ _ h]

theorem ripple_value (as bs : List (Formula n)) (c : Formula n) (x : Bits n)
    (h : as.length=bs.length) :
    evalWord x (ripple as bs c).1 + 2^as.length * bit ((ripple as bs c).2.eval x) =
      evalWord x as+evalWord x bs+bit (c.eval x) := by
  induction as generalizing bs c with
  | nil =>
    cases bs <;> simp_all [ripple,evalWord,wordVal]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have hrec := ih bs (carryF a b c) h
      have hbit := bit_arith (a.eval x) (b.eval x) (c.eval x)
      simp only [ripple,evalWord,List.map_cons,wordVal,List.length_cons,pow_succ,sumF_eval] at *
      rw [carryF_eval] at hrec
      have he : 2^as.length*2*bit ((ripple as bs (carryF a b c)).2.eval x) =
          2*(2^as.length*bit ((ripple as bs (carryF a b c)).2.eval x)) := by ring
      rw [he]
      omega

theorem wordVal_bound (as : List Bool) : wordVal as < 2^as.length := by
  induction as with
  | nil => simp [wordVal]
  | cons a as ih =>
    simp only [wordVal,List.length_cons,pow_succ]
    cases a <;> simp [bit] <;> omega

theorem evalWord_bound (as : List (Formula n)) (x : Bits n) : evalWord x as < 2^as.length := by
  simpa [evalWord] using wordVal_bound (as.map (Formula.eval x))

theorem complement_value (as : List (Formula n)) (x : Bits n) :
    evalWord x (as.map Formula.neg)+evalWord x as = 2^as.length-1 := by
  induction as with
  | nil => simp [evalWord,wordVal]
  | cons a as ih =>
    simp only [List.map_cons,evalWord,wordVal,Formula.eval,List.length_cons,pow_succ,List.map_map] at *
    have hpos : 0 < 2^as.length := Nat.pow_pos (by decide)
    cases h : a.eval x <;> simp [h,bit] <;> omega

def satSub (as bs : List (Formula n)) : List (Formula n) :=
  let r := ripple as (bs.map Formula.neg) (.lit true)
  r.1.map fun a => .and a r.2

def geF (as bs : List (Formula n)) : Formula n :=
  (ripple as (bs.map Formula.neg) (.lit true)).2

theorem geF_eval (as bs : List (Formula n)) (x : Bits n) (h : as.length=bs.length) :
    (geF as bs).eval x = true ↔ evalWord x bs  ≤  evalWord x as := by
  have he := ripple_value as (bs.map Formula.neg) (.lit true) x (by simpa using h)
  have hc := complement_value bs x
  have hb := evalWord_bound (ripple as (bs.map Formula.neg) (.lit true)).1 x
  rw [ripple_length _ _ _ (by simpa using h)] at hb
  have hpos : 0 < 2^as.length := Nat.pow_pos (by decide)
  rw [← h] at hc
  unfold geF
  cases hcarry : (ripple as (bs.map Formula.neg) (.lit true)).2.eval x <;>
    simp [Formula.eval,bit,hcarry] at he ⊢ <;> omega

theorem wordVal_zero (as : List Bool) (h : ∀ a∈as, a=false) : wordVal as=0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [wordVal,h a (by simp),ih (fun b hb => h b (by simp [hb]))]
    rfl

theorem satSub_eval (as bs : List (Formula n)) (x : Bits n) (h : as.length=bs.length) :
    evalWord x (satSub as bs)=evalWord x as-evalWord x bs := by
  let r := ripple as (bs.map Formula.neg) (.lit true)
  have he := ripple_value as (bs.map Formula.neg) (.lit true) x (by simpa using h)
  have hc := complement_value bs x
  rw [← h] at hc
  have hge := geF_eval as bs x h
  change r.2.eval x = true ↔ _ at hge
  change evalWord x r.1+2^as.length*bit (r.2.eval x) = _ at he
  have hp : 0 < 2^as.length := Nat.pow_pos (by decide)
  change evalWord x (r.1.map fun a => .and a r.2) = _
  by_cases hh : r.2.eval x=true
  · have hmap : evalWord x (r.1.map fun a => Formula.and a r.2) = evalWord x r.1 := by
        unfold evalWord
        simp [List.map_map,Function.comp_def,Formula.eval,hh]
    rw [hmap]
    have hge' := hge.mp hh
    have he' : evalWord x r.1+2^as.length=evalWord x as+evalWord x (bs.map Formula.neg)+1 := by
      simpa [bit,hh,Formula.eval] using he
    omega
  · have hf : r.2.eval x=false := by cases h : r.2.eval x <;> simp_all
    have hz : evalWord x (r.1.map fun a => Formula.and a r.2)=0 := by
      unfold evalWord
      apply wordVal_zero
      intro b hb
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp ‹a ∈ _›
      simp [Formula.eval,hf]
    rw [hz]
    have hn : ¬evalWord x bs  ≤  evalWord x as := fun h => hh (hge.mpr h)
    omega

theorem satSub_length (as bs : List (Formula n)) (h : as.length=bs.length) :
    (satSub as bs).length=as.length := by
  unfold satSub
  rw [List.length_map]
  exact ripple_length _ _ _ (by simpa using h)


theorem ripple_cost (as bs : List (Formula n)) (c : Formula n) (B : Nat)
    (h : as.length=bs.length)
    (ha : ∀ f∈as, f.cost  ≤  B) (hb : ∀ f∈bs, f.cost  ≤  B) :
    (ripple as bs c).2.cost  ≤  c.cost+(4*B+4)*as.length ∧
    ∀ f∈(ripple as bs c).1, f.cost  ≤  8*B+2*(c.cost+(4*B+4)*as.length)+12 := by
  induction as generalizing bs c with
  | nil =>
    simp [ripple]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have hac := ha a (by simp)
      have hbc := hb b (by simp)
      have hc : (carryF a b c).cost  ≤  c.cost+4*B+4 := by
        simp [carryF,Formula.cost]
        omega
      obtain ⟨hr,hs⟩ := ih bs (carryF a b c) h
        (fun f hf => ha f (by simp [hf])) (fun f hf => hb f (by simp [hf]))
      simp only [ripple,List.length_cons,Nat.mul_succ]
      refine ⟨by omega,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · simp [sumF,xorF,Formula.cost]
        omega
      · have := hs f hf
        omega

def constWord (w v : Nat) : List (Formula n) :=
  match w with
  | 0 => []
  | w+1 => .lit (decide (v%2=1)) :: constWord w (v/2)

@[simp] theorem constWord_length (w v : Nat) : (constWord (n:=n) w v).length=w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [constWord,ih]
theorem constWord_cost (w v : Nat) : ∀ f∈constWord (n:=n) w v, f.cost  ≤  1 := by
  induction w generalizing v with
  | zero => simp [constWord]
  | succ w ih =>
    intro f hf
    simp only [constWord,List.mem_cons] at hf
    rcases hf with rfl|hf
    · rfl
    · exact ih _ _ hf

theorem constWord_eval (w v : Nat) (x : Bits n) (h : v < 2^w) :
    evalWord x (constWord w v)=v := by
  induction w generalizing v with
  | zero =>
    have hv : v=0 := by simpa using h
    simp [hv,constWord,evalWord,wordVal]
  | succ w ih =>
    have hdiv : v/2 < 2^w := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      simpa [pow_succ] using h
    change bit (decide (v%2=1))+2*evalWord x (constWord w (v/2))=v
    rw [ih _ hdiv]
    have hm := Nat.mod_lt v (by decide : 0 < 2)
    have he := Nat.mod_add_div v 2
    by_cases hh : v%2=1 <;> simp [bit,hh] <;> omega

def muxF (c a b : Formula n) : Formula n := .or (.and c a) (.and (.neg c) b)
def muxWord (c : Formula n) (as bs : List (Formula n)) : List (Formula n) :=
  List.zipWith (muxF c) as bs

theorem muxF_eval (c a b : Formula n) (x : Bits n) :
    (muxF c a b).eval x = if c.eval x then a.eval x else b.eval x := by
  cases h : c.eval x <;> simp [muxF,Formula.eval,h]

theorem muxWord_eval (c : Formula n) (as bs : List (Formula n)) (x : Bits n)
    (h : as.length=bs.length) :
    evalWord x (muxWord c as bs)=if c.eval x then evalWord x as else evalWord x bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [muxWord,evalWord,wordVal]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have he := ih bs h
      simp only [muxWord, List.zipWith_cons_cons,evalWord,List.map_cons,wordVal,muxF_eval] at *
      cases hh : c.eval x <;> simp_all

theorem muxWord_length (c : Formula n) (as bs : List (Formula n)) (h : as.length=bs.length) :
    (muxWord c as bs).length=as.length := by
  simp [muxWord,List.length_zipWith,h]

theorem muxWord_cost (c : Formula n) (as bs : List (Formula n)) (B : Nat)
    (ha : ∀ f∈as, f.cost  ≤  B) (hb : ∀ f∈bs, f.cost  ≤  B) :
    ∀ f∈muxWord c as bs, f.cost  ≤  2*c.cost+2*B+4 := by
  induction as generalizing bs with
  | nil => simp [muxWord]
  | cons a as ih =>
    cases bs with
    | nil => simp [muxWord]
    | cons b bs =>
      intro f hf
      simp only [muxWord,List.zipWith_cons_cons,List.mem_cons] at hf
      rcases hf with rfl|hf
      · have ha' := ha a (by simp)
        have hb' := hb b (by simp)
        simp [muxF,Formula.cost]
        omega
      · exact ih bs (fun f hf => ha f (by simp [hf])) (fun f hf => hb f (by simp [hf])) _ hf

theorem satSub_cost (as bs : List (Formula n)) (B : Nat)
    (h : as.length=bs.length) (ha : ∀ f∈as, f.cost  ≤  B) (hb : ∀ f∈bs, f.cost  ≤  B) :
    ∀ f∈satSub as bs, f.cost  ≤  40*(B+1)*(as.length+1) := by
  have H : ∀ f∈bs.map Formula.neg, f.cost  ≤  B+1 := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact Nat.add_le_add_right (hb g hg) 1
  obtain ⟨hc,hs⟩ := ripple_cost as (bs.map Formula.neg) (.lit true) (B+1)
    (by simpa using h) (fun f hf => (ha f hf).trans (by omega)) H
  intro f hf
  unfold satSub at hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  have hg' := hs g hg
  simp only [Formula.cost] at hc hg' ⊢
  -- expand the coarse polynomial bound
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *
  omega

end GapTreeProof

open WitnessIsolation.AffineCollapse ParityCircuitProof
namespace GapTreeProof
noncomputable section
variable {n w : ℕ}

abbrev Word (n w : ℕ) := Fin w → Formula n
def decodeLE {w : ℕ} (x : Bits w) : Nat := wordVal (List.ofFn x)
def wordFn (a : Word n w) (x : Bits n) : Bits w := fun i => (a i).eval x
def value (a : Word n w) (x : Bits n) : Nat := decodeLE (wordFn a x)

theorem value_list (a : Word n w) (x : Bits n) :
    value a x=evalWord x (List.ofFn a) := by
  unfold value decodeLE wordFn evalWord
  rw [List.map_ofFn]
  rfl

def fromList (l : List (Formula n)) (h : l.length=w) : Word n w :=
  fun i => l[i.val]'(by omega)

@[simp] theorem ofFn_fromList (l : List (Formula n)) (h : l.length=w) :
    List.ofFn (fromList l h)=l := by
  subst w
  exact List.ofFn_get l

theorem fromList_value (l : List (Formula n)) (h : l.length=w) (x : Bits n) :
    value (fromList l h) x=evalWord x l := by rw [value_list,ofFn_fromList]

theorem fromList_cost (l : List (Formula n)) (h : l.length=w) (B : ℕ)
    (hb : ∀ a∈l, a.cost  ≤  B) (i : Fin w) : (fromList l h i).cost  ≤  B :=
  hb _ (List.getElem_mem _)

theorem list_cost (a : Word n w) (B : ℕ) (ha : ∀ i, (a i).cost  ≤  B) :
    ∀ f∈List.ofFn a, f.cost  ≤  B := by
  intro f hf
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  exact ha i

def varW (f : Fin w → Fin n) : Word n w := fun i => .var (f i)
def litW (w v : ℕ) : Word n w := fromList (constWord w v) (constWord_length w v)

@[simp] theorem varW_value (f : Fin w → Fin n) (x : Bits n) :
    value (varW f) x=decodeLE (x ∘ f) := rfl

theorem litW_value (w v : ℕ) (x : Bits n) (hv : v < 2^w) : value (litW w v) x=v := by
  rw [litW,fromList_value,constWord_eval _ _ _ hv]

def addW (a b : Word n w) : Word n w :=
  fromList (ripple (List.ofFn a) (List.ofFn b) (.lit false)).1
    (by rw [ripple_length _ _ _ (by simp)]; simp)

def subW (a b : Word n w) : Word n w :=
  fromList (satSub (List.ofFn a) (List.ofFn b))
    (by rw [satSub_length _ _ (by simp)]; simp)

def compareW (a b : Word n w) : Formula n := geF (List.ofFn a) (List.ofFn b)

def chooseW (c : Formula n) (a b : Word n w) : Word n w :=
  fromList (muxWord c (List.ofFn a) (List.ofFn b))
    (by rw [muxWord_length _ _ _ (by simp)]; simp)

theorem addW_value (a b : Word n w) (x : Bits n)
    (h : value a x+value b x < 2^w) :
    value (addW a b) x=value a x+value b x := by
  have he := ripple_value (List.ofFn a) (List.ofFn b) (.lit false) x (by simp)
  simp only [List.length_ofFn,Formula.eval,bit,Bool.false_eq_true,if_false,Nat.add_zero] at he
  rw [←value_list,←value_list] at he
  rw [addW,fromList_value]
  cases hc : (ripple (List.ofFn a) (List.ofFn b) (.lit false)).2.eval x <;>
    simp [hc,bit] at he <;> omega

@[simp] theorem subW_value (a b : Word n w) (x : Bits n) :
    value (subW a b) x=value a x-value b x := by
  rw [subW,fromList_value,satSub_eval _ _ _ (by simp),value_list,value_list]

theorem compareW_eval (a b : Word n w) (x : Bits n) :
    (compareW a b).eval x=true ↔ value b x  ≤  value a x := by
  rw [compareW,geF_eval _ _ _ (by simp),value_list,value_list]

theorem chooseW_value (c : Formula n) (a b : Word n w) (x : Bits n) :
    value (chooseW c a b) x=if c.eval x then value a x else value b x := by
  rw [chooseW,fromList_value,muxWord_eval _ _ _ _ (by simp),value_list,value_list]

theorem value_bound (a : Word n w) (x : Bits n) : value a x < 2^w := by
  rw [value_list]
  simpa using evalWord_bound (List.ofFn a) x

def extendW (a : Word n w) : Word n (w+1) := Fin.addCases a (fun _ => .lit false)

theorem wordVal_append (xs ys : List Bool) :
    wordVal (xs++ys)=wordVal xs+2^xs.length*wordVal ys := by
  induction xs with
  | nil => simp [wordVal]
  | cons a xs ih => simp only [List.cons_append,wordVal,ih,List.length_cons,pow_succ]; ring

theorem extendW_value (a : Word n w) (x : Bits n) :
    value (extendW a) x=value a x := by
  unfold value decodeLE wordFn extendW
  rw [List.ofFn_add,wordVal_append]
  simp [Formula.eval,wordVal,bit,Fin.addCases_left,Fin.addCases_right]
  congr 1
  apply congrArg List.ofFn
  funext i
  congr 1
  have he : Fin.castLE (by omega : w  ≤  w+1) i = Fin.castAdd 1 i := Fin.ext rfl
  rw [he,Fin.addCases_left]

theorem cost_extend (a : Word n w) (B : Nat) (hB : 1  ≤  B)
    (ha : ∀ i, (a i).cost  ≤  B) : ∀ i, (extendW a i).cost  ≤  B := by
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simpa [extendW] using ha a
  · simpa [extendW,Formula.cost] using hB

theorem cost_lit (w v : Nat) : ∀ i, (litW (n:=n) w v i).cost  ≤  1 :=
  fromList_cost _ _ _ (constWord_cost _ _)

theorem cost_add (a b : Word n w) (B : Nat) (ha:∀ i,(a i).cost  ≤  B) (hb:∀ i,(b i).cost  ≤  B) :
    ∀ i, (addW a b i).cost  ≤  40*(B+1)*(w+1) := by
  obtain ⟨_,he⟩ := ripple_cost (List.ofFn a) (List.ofFn b) (.lit false) B
    (by simp) (list_cost a B ha) (list_cost b B hb)
  intro i
  apply fromList_cost
  intro f hf
  have h := he f hf
  simp only [List.length_ofFn,Formula.cost] at h
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem cost_sub (a b : Word n w) (B : Nat) (ha:∀ i,(a i).cost  ≤  B) (hb:∀ i,(b i).cost  ≤  B) :
    ∀ i, (subW a b i).cost  ≤  40*(B+1)*(w+1) := by
  intro i
  apply fromList_cost
  intro f hf
  simpa using satSub_cost (List.ofFn a) (List.ofFn b) B (by simp) (list_cost a B ha) (list_cost b B hb) f hf

theorem cost_compare (a b : Word n w) (B : Nat) (ha:∀ i,(a i).cost  ≤  B) (hb:∀ i,(b i).cost  ≤  B) :
    (compareW a b).cost  ≤  10*(B+1)*(w+1) := by
  have hb' : ∀ f∈(List.ofFn b).map Formula.neg, f.cost  ≤  B+1 := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact Nat.add_le_add_right (list_cost b B hb g hg) 1
  have he := (ripple_cost (List.ofFn a) ((List.ofFn b).map Formula.neg) (.lit true) (B+1)
      (by simp) (fun f hf => (list_cost a B ha f hf).trans (by omega)) hb').1
  change (compareW a b).cost  ≤  _ at he
  simp only [List.length_ofFn,Formula.cost,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem cost_choose (c : Formula n) (a b : Word n w) (B : Nat)
    (hc:c.cost  ≤  B) (ha:∀ i,(a i).cost  ≤  B) (hb:∀ i,(b i).cost  ≤  B) :
    ∀ i, (chooseW c a b i).cost  ≤  4*(B+1) := by
  intro i
  apply fromList_cost
  intro f hf
  have he := muxWord_cost c (List.ofFn a) (List.ofFn b) B (list_cost a B ha) (list_cost b B hb) f hf
  omega

def encodeLE (w v : ℕ) : Bits w :=
  fun i => ((litW (n:=0) w v) i).eval (fun j => Fin.elim0 j)

theorem decode_encode (w v : ℕ) (hv : v < 2^w) : decodeLE (encodeLE w v)=v :=
  litW_value w v (fun j => Fin.elim0 j) hv

end
end GapTreeProof

open WitnessIsolation.AffineCollapse
namespace ParityCircuitProof
theorem formula_sum_le {k m : ℕ} (fs : Fin m → Formula k) (B : ℕ)
    (hb : ∀ j, (fs j).cost   ≤   B) :
    ((List.ofFn fs).map Formula.cost).sum   ≤   B*m := by
  have h (l : List (Formula k)) (hl : ∀ a ∈ l, a.cost   ≤   B) :
      (l.map Formula.cost).sum   ≤   B*l.length := by
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha := hl a (by simp)
      have hs := ih (fun f hf => hl f (by simp [hf]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.mul_succ]
      omega
  simpa using h (List.ofFn fs) (by intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; exact hb j)


end ParityCircuitProof

open WitnessIsolation.AffineCollapse ParityCircuitProof Finset
namespace GapTreeProof
noncomputable section
variable {w : ℕ}

theorem wordVal_inj (as bs : List Bool) (hlen : as.length=bs.length)
    (hv : wordVal as=wordVal bs) : as=bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length=bs.length := by simpa using hlen
      have hbit : a=b := by
        simp only [wordVal] at hv
        cases a <;> cases b <;> simp [bit] at hv ⊢ <;> omega
      subst b
      have htail : wordVal as=wordVal bs := by simp only [wordVal] at hv; omega
      rw [ih bs hlen' htail]

theorem decodeLE_injective (w : ℕ) : Function.Injective (@decodeLE w) := by
  intro x y h
  have he : List.ofFn x=List.ofFn y := wordVal_inj _ _ (by simp) h
  funext i
  have h' := congrArg (fun l : List Bool => l.getD i.val false) he
  simpa [List.getD] using h'

theorem decodeLE_bound (x : Bits w) : decodeLE x < 2^w := by
  simpa [decodeLE] using wordVal_bound (List.ofFn x)

theorem decodeLE_zero (w : ℕ) : decodeLE (fun _ : Fin w => false)=0 := by
  unfold decodeLE
  apply wordVal_zero
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
  rfl

theorem decodeLE_sum (x : Bits w) : decodeLE x = ∑ i : Fin w, if x i then 2^i.val else 0 := by
  induction w with
  | zero => simp [decodeLE,wordVal]
  | succ w ih =>
    unfold decodeLE
    rw [List.ofFn_succ,wordVal]
    change bit (x 0)+2*decodeLE (fun i : Fin w => x i.succ)=_
    rw [ih,Fin.sum_univ_succ]
    have hh : bit (x 0)=(if x 0 then 2^(0:Nat) else 0) := by cases x 0 <;> rfl
    rw [hh,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ,pow_succ]
    cases h : x i.succ <;> simp [h,Nat.mul_comm]

theorem decodeLE_rev (x : Bits w) : decodeLE (x ∘ Fin.rev) =
    ∑ i : Fin w, if x i then 2^(w-1-i.val) else 0 := by
  rw [decodeLE_sum,← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin w))
    (fun i => if x i then 2^(w-1-i.val) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_def, Fin.revPerm_apply,Fin.val_rev]
  have hi := i.isLt
  rw [show w-1-(w-(i.val+1))=i.val by omega]

theorem value_encode (w v : ℕ) (h : v < 2^w) :
    ∀ x : Bits w, decodeLE x=v → x=encodeLE w v := by
  intro x hx
  exact decodeLE_injective w (hx.trans (decode_encode _ _ h).symm)

def fieldBits {n w : ℕ} (x : Bits (n*w)) (a : Fin n) : Bits w :=
  fun i => x (finProdFinEquiv (a,i))

def packFields {n w : ℕ} (f : Fin n → Bits w) : Bits (n*w) :=
  fun i => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] theorem field_pack {n w : ℕ} (f : Fin n → Bits w) (a : Fin n) :
    fieldBits (packFields f) a=f a := by
  funext i
  simp only [fieldBits,packFields,Equiv.symm_apply_apply]

def fieldWord {n w : ℕ} (a : Fin n) : Word (n*w) w :=
  varW (fun i => finProdFinEquiv (a,i))

@[simp] theorem fieldWord_value {n w : ℕ} (a : Fin n) (x : Bits (n*w)) :
    value (fieldWord a) x=decodeLE (fieldBits x a) := rfl

theorem realizeFields {n m w : ℕ} (f : Fin m → Word n w) (B : ℕ)
    (hf : ∀ a i, (f a i).cost  ≤  B) :
    ∃ c : Circuit n (m*w), c.size  ≤  B*(m*w) ∧
      ∀ x a, fieldBits (c.eval x) a=wordFn (f a) x := by
  let fs : Fin (m*w) → Formula n := fun i => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  obtain ⟨c,hc,he⟩ := compile_formulas (inputCircuit n) fs
  have h := formula_sum_le fs B (by intro i; exact hf _ _)
  refine ⟨c,?_,?_⟩
  · change c.size  ≤  0+_ at hc
    omega
  · intro x a
    funext i
    change c.eval x (finProdFinEquiv (a,i))=_
    rw [he,input_eval]
    simp only [fs,Equiv.symm_apply_apply,wordFn]
end
end GapTreeProof

open WitnessIsolation.AffineCollapse ParityCircuitProof
namespace GapTreeProof
noncomputable section
def natBit (v j : ℕ) : Bool := decide (v/2^j%2=1)
theorem natBit_succ (v j : ℕ) : natBit v (j+1)=natBit (v/2) j := by
  simp [natBit,pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm]
theorem decode_natBit (w v : ℕ) (hv : v < 2^w) :
    decodeLE (fun i : Fin w => natBit v i.val)=v := by
  induction w generalizing v with
  | zero =>
    have : v=0 := by simpa using hv
    subst v
    simp [decodeLE,wordVal]
  | succ w ih =>
    unfold decodeLE
    rw [List.ofFn_succ, wordVal]
    change bit (natBit v 0)+2*decodeLE (fun i : Fin w => natBit v (i.val+1))=v
    simp only [natBit_succ]
    rw [ih _ (by apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr; simpa [pow_succ] using hv)]
    have hm := Nat.mod_lt v (by decide : 0 < 2)
    have he := Nat.mod_add_div v 2
    by_cases h : v%2=1 <;> simp [natBit,bit,h] <;> omega
theorem natBit_encode (w v : ℕ) (hv : v < 2^w) :
    encodeLE w v = fun i => natBit v i.val := by
  apply decodeLE_injective w
  rw [decode_encode _ _ hv,decode_natBit _ _ hv]
theorem natBit_zero (v j : ℕ) (hv : v < 2^j) : natBit v j=false := by
  simp [natBit,Nat.div_eq_of_lt hv]
theorem field_value_of_decode {n w : ℕ} (x : Bits (n*w)) (a : Fin n)
    (v : ℕ) (hv : v < 2^w) (he : decodeLE (fieldBits x a)=v) :
    fieldBits x a = fun i => natBit v i.val := by
  apply decodeLE_injective w
  rw [he,decode_natBit _ _ hv]
end
end GapTreeProof

open WitnessIsolation.AffineCollapse ParityCircuitProof GapTreeProof
namespace PrepareFour
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def fourCopies {r w : ℕ} (c : Circuit r w) : Circuit (4*r) (4*w) :=
  let ci (a : Fin 4) := compose (wireCircuit (fun j : Fin r => finProdFinEquiv (a,j))) c
  let cc := parallel (parallel (ci 0) (ci 1)) (parallel (ci 2) (ci 3))
  compose cc (wireCircuit (Fin.cast (by omega : 4*w=(w+w)+(w+w))))

theorem fourCopies_size {r w : ℕ} (c : Circuit r w) : (fourCopies c).size=4*c.size := by
  simp [fourCopies,compose_size]
  omega

theorem fourCopies_eval {r w : ℕ} (c : Circuit r w) (x : Bits (4*r)) (a : Fin 4) :
    fieldBits ((fourCopies c).eval x) a=c.eval (fieldBits x a) := by
  funext j
  simp only [fourCopies,compose_eval,parallel_eval,wire_eval,Function.comp_def,fieldBits]
  fin_cases a <;> simp only [id_eq]
  · have he : Fin.cast (by omega : 4*w=(w+w)+(w+w)) (finProdFinEquiv ((0:Fin 4),j)) =
        Fin.castAdd (w+w) (Fin.castAdd w j) := by apply Fin.ext; simp [finProdFinEquiv]
    erw [he,pair_left,pair_left]
    rfl
  · have he : Fin.cast (by omega : 4*w=(w+w)+(w+w)) (finProdFinEquiv ((1:Fin 4),j)) =
        Fin.castAdd (w+w) (Fin.natAdd w j) := by apply Fin.ext; simp [finProdFinEquiv]
    erw [he,pair_left,pair_right]
    rfl
  · have he : Fin.cast (by omega : 4*w=(w+w)+(w+w)) (finProdFinEquiv ((2:Fin 4),j)) =
        Fin.natAdd (w+w) (Fin.castAdd w j) := by apply Fin.ext; simp [finProdFinEquiv]; omega
    erw [he,pair_right,pair_left]
    rfl
  · have he : Fin.cast (by omega : 4*w=(w+w)+(w+w)) (finProdFinEquiv ((3:Fin 4),j)) =
        Fin.natAdd (w+w) (Fin.natAdd w j) := by apply Fin.ext; simp [finProdFinEquiv]; omega
    erw [he,pair_right,pair_right]
    rfl

def readWord (w : ℕ) (a : Fin 4) : Word (4*(1+w)) w :=
  varW (fun i => finProdFinEquiv (a,Fin.natAdd 1 i.rev))
def extWord (w : ℕ) (a : Fin 4) : Word (4*(1+w)) (w+2) :=
  extendW (extendW (readWord w a))
def sumWord (w : ℕ) : Word (4*(1+w)) (w+2) :=
  addW (addW (extWord w 0) (extWord w 1)) (addW (extWord w 2) (extWord w 3))
def allFlags (w : ℕ) : Formula (4*(1+w)) :=
  Formula.and (Formula.and (.var (finProdFinEquiv ((0:Fin 4),(0:Fin (1+w))))) (.var (finProdFinEquiv ((1:Fin 4),(0:Fin (1+w))))))
    (Formula.and (.var (finProdFinEquiv ((2:Fin 4),(0:Fin (1+w))))) (.var (finProdFinEquiv ((3:Fin 4),(0:Fin (1+w))))))
def validFlag (w K : ℕ) : Formula (4*(1+w)) :=
  Formula.and (allFlags w) (compareW (litW (w+2) K) (sumWord w))
def combineForms (w K : ℕ) : Fin (1+w) → Formula (4*(1+w)) :=
  Fin.addCases (fun _ => validFlag w K) (fun i : Fin w => sumWord w (Fin.castAdd 2 i.rev))

theorem extWord_value (w : ℕ) (x : Bits (4*(1+w))) (a : Fin 4) :
    value (extWord w a) x=decodeLE (fun i : Fin w => fieldBits x a (Fin.natAdd 1 i.rev)) := by
  simp [extWord,extendW_value,readWord,varW_value,fieldBits,Function.comp_def]

def inputVal (w : ℕ) (x : Bits (4*(1+w))) (a : Fin 4) : ℕ :=
  decodeLE (fun i : Fin w => fieldBits x a (Fin.natAdd 1 i.rev))

theorem sumWord_value (w : ℕ) (x : Bits (4*(1+w))) :
    value (sumWord w) x=∑ i : Fin 4, inputVal w x i := by
  have hv (a : Fin 4) : value (extWord w a) x=inputVal w x a := extWord_value w x a
  have hb (a : Fin 4) : inputVal w x a < 2^w := decodeLE_bound _
  have hpow : 2^(w+2)=4*2^w := by rw [pow_add]; omega
  have he (a b : Fin 4) : value (addW (extWord w a) (extWord w b)) x=inputVal w x a+inputVal w x b := by
    rw [addW_value,hv,hv]
    rw [hv,hv,hpow]; have := hb a; have := hb b; omega
  unfold sumWord
  rw [addW_value,he,he]
  · simp [Fin.sum_univ_succ,Nat.add_assoc]
  · rw [he,he,hpow]
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
    omega

theorem validFlag_eval (w K : ℕ) (hK : K < 2^w) (x : Bits (4*(1+w))) :
    (validFlag w K).eval x=true ↔
      (∀ a : Fin 4, fieldBits x a 0=true) ∧ (∑ a : Fin 4, inputVal w x a)  ≤  K := by
  unfold validFlag allFlags
  simp only [Formula.eval,Bool.and_eq_true,compareW_eval,sumWord_value,
    litW_value _ _ _ (hK.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w  ≤  w+2)))]
  constructor
  · rintro ⟨⟨⟨h0,h1⟩,h2,h3⟩,hs⟩
    refine ⟨?_,hs⟩
    intro a; fin_cases a <;> assumption
  · rintro ⟨h,hs⟩
    exact ⟨⟨⟨h 0,h 1⟩,h 2,h 3⟩,hs⟩

theorem combineForms_eval (w K : ℕ) (hK : K < 2^w) (x : Bits (4*(1+w))) :
    (∀ a : Fin 4, fieldBits x a 0=true) ∧ (∑ a : Fin 4, inputVal w x a)  ≤  K →
    (fun i : Fin w => (combineForms w K (Fin.natAdd 1 i)).eval x) =
       QAlgorithms.natToBits w (∑ a : Fin 4, inputVal w x a) := by
  intro h
  let v := ∑ a : Fin 4, inputVal w x a
  have hv : v < 2^w := h.2.trans_lt hK
  have hv' : v < 2^(w+2) := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega : w  ≤  w+2))
  have he : wordFn (sumWord w) x = fun j => natBit v j.val := by
    apply decodeLE_injective (w+2)
    rw [decode_natBit _ _ hv']
    exact sumWord_value w x
  have hbits : QAlgorithms.natToBits w v=fun j => natBit v (w-1-j.val) := by
    have hnat : QAlgorithms.bitsToNat (QAlgorithms.natToBits w v)=v := by
      rw [←QAlgorithms.bitsEquivFin_apply]
      simp [QAlgorithms.natToBits,Nat.mod_eq_of_lt hv]
    have hh : decodeLE (QAlgorithms.natToBits w v ∘ Fin.rev)=v := by rw [decodeLE_rev]; exact hnat
    have hh' : QAlgorithms.natToBits w v ∘ Fin.rev=fun j : Fin w => natBit v j.val := by
      apply decodeLE_injective w
      rw [hh,decode_natBit _ _ hv]
    funext j
    have hh'' := congrFun hh' j.rev
    simpa [Function.comp_def,Fin.val_rev,show w-(j.val+1)=w-1-j.val by omega] using hh''
  funext i
  rw [hbits]
  simp only [combineForms,Fin.addCases_right]
  have hh := congrFun he (Fin.castAdd 2 i.rev)
  simpa [wordFn,Fin.val_rev,show w-(i.val+1)=w-1-i.val by omega] using hh


theorem extWord_cost (w : ℕ) (a : Fin 4) :
    ∀ j, (extWord w a j).cost  ≤  1 := by
  apply cost_extend _ _ (by decide)
  apply cost_extend _ _ (by decide)
  intro j
  simp [readWord,varW,Formula.cost]

theorem sumWord_cost (w : ℕ) :
    ∀ j, (sumWord w j).cost  ≤  4000*(w+3)^2 := by
  have hp (a b : Fin 4) := cost_add _ _ 1 (extWord_cost w a) (extWord_cost w b)
  intro j
  have h := cost_add (addW (extWord w 0) (extWord w 1)) (addW (extWord w 2) (extWord w 3)) (80*(w+3))
    (hp 0 1) (hp 2 3) j
  exact h.trans (by ring_nf; omega)

theorem combineForms_cost (w K : ℕ) (j : Fin (1+w)) :
    (combineForms w K j).cost  ≤  50000*(w+3)^3 := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp only [combineForms,Fin.addCases_left,validFlag,allFlags,Formula.cost]
    have hc := cost_compare (litW (w+2) K) (sumWord w) (4000*(w+3)^2)
      (fun i => (cost_lit _ _ i).trans (by ring_nf; omega)) (sumWord_cost w)
    ring_nf at hc ⊢
    omega
  · simp only [combineForms,Fin.addCases_right]
    exact (sumWord_cost w _).trans (by ring_nf; omega)

theorem combineCircuit (w K : ℕ) :
    ∃ c : Circuit (4*(1+w)) (1+w), c.size  ≤  50000*(w+3)^3*(1+w) ∧
      ∀ x j, c.eval x j=(combineForms w K j).eval x := by
  obtain ⟨c,hc,he⟩ := compile_formulas (inputCircuit (4*(1+w))) (combineForms w K)
  refine ⟨c,?_,?_⟩
  · change c.size  ≤  0+_ at hc
    have hs := formula_sum_le (combineForms w K) (50000*(w+3)^3) (combineForms_cost w K)
    omega
  · intro x j
    rw [he,input_eval]

theorem cube_pow_bound (w : ℕ) : w^3  ≤  100*2^(w-1) := by
  induction w with
  | zero => norm_num
  | succ w ih =>
    by_cases hw : w  ≤  3
    · interval_cases w <;> norm_num
    · have he : w ≥ 4 := by omega
      have hpoly : (w+1)^3  ≤  2*w^3 := by
        obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le he
        ring_nf
        omega
      have hp : 2^(w+1-1)=2*2^(w-1) := by
        rw [show w+1-1=(w-1)+1 by omega,pow_succ,Nat.mul_comm]
      rw [hp]
      omega

theorem combine_cost_bound (K : ℕ) (hK : 1  ≤  K) :
    let w := Nat.clog 2 (K+1)
    50000*(w+3)^3*(1+w)  ≤  640000000*K*w := by
  let w := Nat.clog 2 (K+1)
  have hw : 1  ≤  w := Nat.clog_pos (by decide) (by omega)
  have hp : 2^(w-1)  ≤  K := by
    have hh := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < K+1 by omega)
    change 2^(w-1) < K+1 at hh
    omega
  have hc := (cube_pow_bound w).trans (Nat.mul_le_mul_left _ hp)
  have h1 : (w+3)^3  ≤  64*w^3 := by
    calc
      _   ≤   (4*w)^3 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have h2 : 1+w  ≤  2*w := by omega
  calc
    50000*(w+3)^3*(1+w)   ≤   50000*(64*w^3)*(2*w) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = 6400000*w^3*w := by ring
    _   ≤   6400000*(100*K)*w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
    _ = _ := by ring

end
end PrepareFour



open WitnessIsolation.AffineCollapse ParityCircuitProof GapTreeProof PrepareFour
open QAlgorithms (Qubits natToBits bitsToNat bitsEquivFin bitsEquivFin_apply)
open ConstOverheadCompile.Main.Supplement.AppendixModels
open Finset
namespace PrepareSampler
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem sampleOutput_some (K : ℕ) (x : Qubits (1+Nat.clog 2 (K+1))) (k : Fin (K+1)) :
    sampleOutput K x=some k ↔ x 0=true ∧ sampleValue K x=k.val := by
  unfold sampleOutput
  by_cases h : x 0=true
  · by_cases hv : sampleValue K x < K+1
    · simp [h,hv,Fin.ext_iff]
    · simp [h,hv]
      intro he
      have := k.isLt
      omega
  · simp [h]

def natOutput (K : ℕ) (x : Qubits (1+Nat.clog 2 (K+1))) : Option ℕ :=
  (sampleOutput K x).map Fin.val

theorem natOutput_some (K : ℕ) (x : Qubits (1+Nat.clog 2 (K+1))) (k : Fin (K+1)) :
    natOutput K x=some k.val ↔ sampleOutput K x=some k := by
  unfold natOutput
  cases h : sampleOutput K x with
  | none => simp
  | some a => simp [Fin.ext_iff]

theorem natOutput_success (K : ℕ) (x : Qubits (1+Nat.clog 2 (K+1)))
    (hb : x 0=true → sampleValue K x  ≤  K) :
    (natOutput K x).isSome=true ↔ x 0=true := by
  unfold natOutput sampleOutput
  by_cases h : x 0=true
  · simp [h,show sampleValue K x < K+1 by have := hb h; omega]
  · simp [h]

theorem natOutput_value (K : ℕ) (x : Qubits (1+Nat.clog 2 (K+1)))
    (hb : x 0=true → sampleValue K x  ≤  K) (h : x 0=true) :
    (natOutput K x).getD 0=sampleValue K x := by
  simp [natOutput,sampleOutput,h,show sampleValue K x < K+1 by have := hb h; omega]

theorem sampleValue_natToBits (K v : ℕ) (f : Bool) (hv : v < 2^(Nat.clog 2 (K+1))) :
    sampleValue K (Fin.append (fun _ : Fin 1 => f) (natToBits (Nat.clog 2 (K+1)) v))=v := by
  unfold sampleValue
  have he : (fun i : Fin (Nat.clog 2 (K+1)) => Fin.append (fun _ : Fin 1 => f) (natToBits (Nat.clog 2 (K+1)) v) (Fin.natAdd 1 i))=natToBits (Nat.clog 2 (K+1)) v := by funext i; simp
  rw [he,←bitsEquivFin_apply]
  simp [natToBits,Nat.mod_eq_of_lt hv]

theorem output_of_combine (K : ℕ) (x : Bits (4*(1+Nat.clog 2 (K+1)))) (k : Fin (K+1))
    (c : Circuit (4*(1+Nat.clog 2 (K+1))) (1+Nat.clog 2 (K+1)))
    (hc : ∀ x j, c.eval x j=(combineForms (Nat.clog 2 (K+1)) K j).eval x) :
    sampleOutput K (c.eval x)=some k ↔
      (∀ a : Fin 4, fieldBits x a 0=true) ∧ ∑ a : Fin 4, sampleValue K (fieldBits x a)=k.val := by
  let w := Nat.clog 2 (K+1)
  have hK : K < 2^w := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (K+1)
    dsimp [w]
    omega
  have hval (a : Fin 4) : inputVal w x a=sampleValue K (fieldBits x a) := by
    unfold inputVal sampleValue
    change decodeLE ((fun i : Fin w => fieldBits x a (Fin.natAdd 1 i)) ∘ Fin.rev)=_
    rw [decodeLE_rev]
    rfl
  have hf : c.eval x 0=true ↔ (∀ a : Fin 4, fieldBits x a 0=true) ∧ ∑ a : Fin 4, inputVal w x a  ≤  K := by
    rw [hc]
    have hzero : combineForms w K 0=validFlag w K := by
      change combineForms w K (Fin.castAdd w (0:Fin 1))=_
      simp [combineForms]
    rw [hzero,validFlag_eval w K hK]
  have hv (h : c.eval x 0=true) : sampleValue K (c.eval x)=∑ a : Fin 4, inputVal w x a := by
    have hcond := hf.mp h
    have hbits := combineForms_eval w K hK x hcond
    have he : (fun i : Fin w => c.eval x (Fin.natAdd 1 i))=natToBits w (∑ a : Fin 4, inputVal w x a) := by
      funext i
      rw [hc]
      exact congrFun hbits i
    unfold sampleValue
    rw [he]
    change bitsToNat (natToBits w (∑ a : Fin 4, inputVal w x a))=_
    rw [←bitsEquivFin_apply]
    simp [natToBits,Nat.mod_eq_of_lt (hcond.2.trans_lt hK)]
  rw [sampleOutput_some]
  constructor
  · rintro ⟨hflag,hk⟩
    rw [hv hflag] at hk
    exact ⟨(hf.mp hflag).1,by simpa only [hval] using hk⟩
  · rintro ⟨hflags,hk⟩
    have hk' : ∑ a : Fin 4, inputVal w x a=k.val := by simpa only [hval] using hk
    have hflag := hf.mpr ⟨hflags,by rw [hk']; exact Nat.le_of_lt_succ k.isLt⟩
    exact ⟨hflag,(hv hflag).trans hk'⟩

theorem combine_success_bound (K : ℕ) (x : Bits (4*(1+Nat.clog 2 (K+1)))) 
    (c : Circuit (4*(1+Nat.clog 2 (K+1))) (1+Nat.clog 2 (K+1)))
    (hc : ∀ x j, c.eval x j=(combineForms (Nat.clog 2 (K+1)) K j).eval x)
    (h : c.eval x 0=true) : sampleValue K (c.eval x)  ≤  K := by
  let w := Nat.clog 2 (K+1)
  have hK : K < 2^w := by
    have := Nat.le_pow_clog (by decide : 1 < 2) (K+1)
    dsimp [w]; omega
  have hf : c.eval x 0=true ↔ (∀ a : Fin 4, fieldBits x a 0=true) ∧ ∑ a : Fin 4, inputVal w x a  ≤  K := by
    rw [hc]
    have hzero : combineForms w K 0=validFlag w K := by
      change combineForms w K (Fin.castAdd w (0:Fin 1))=_
      simp [combineForms]
    rw [hzero,validFlag_eval w K hK]
  have hcond := hf.mp h
  have hbits := combineForms_eval w K hK x hcond
  have he : (fun i : Fin w => c.eval x (Fin.natAdd 1 i))=natToBits w (∑ a : Fin 4, inputVal w x a) := by
    funext i
    rw [hc]
    exact congrFun hbits i
  unfold sampleValue
  rw [he]
  change bitsToNat (natToBits w (∑ a : Fin 4, inputVal w x a))  ≤  K
  rw [←bitsEquivFin_apply]
  simpa [natToBits,Nat.mod_eq_of_lt (hcond.2.trans_lt hK)] using hcond.2

theorem product_count {r : ℕ} (P : (Fin 4 → Bits r) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : Bits (4*r) => P (fun a => fieldBits x a))).card =
      (Finset.univ.filter P).card := by
  classical
  apply Finset.card_bij (fun x _ => fun a => fieldBits x a)
  · intro x hx; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢; exact hx
  · intro x hx y hy he
    funext i
    let a := (finProdFinEquiv.symm i).1
    let j := (finProdFinEquiv.symm i).2
    have hi : finProdFinEquiv (a,j)=i := finProdFinEquiv.apply_symm_apply i
    rw [←hi]
    exact congrFun (congrFun he a) j
  · intro y hy
    refine ⟨packFields y,?_,?_⟩
    · simpa using hy
    · funext a; exact field_pack y a

theorem four_sampler_from
    (K : ℕ) (hK : 1  ≤  K) (r : ℕ) (c : BoolCircuit r (1+Nat.clog 2 (K+1)))
    (hvalid : ∀ x : Qubits r, c.eval x 0=true → sampleValue K (c.eval x)  ≤  K)
    (hlaw : ∀ k : Fin (K+1), (((Finset.univ.filter (fun x : Qubits r => sampleOutput K (c.eval x)=some k)).card:ℚ)/(2:ℚ)^r) =
      samplerEta K/(3*(k.val.factorial:ℚ))) :
    ∃ d : BoolCircuit (4*r) (1+Nat.clog 2 (K+1)),
      d.size  ≤  4*c.size+640000000*K*Nat.clog 2 (K+1) ∧
      (∀ x, d.eval x 0=true → sampleValue K (d.eval x)  ≤  K) ∧
      ∀ k : Fin (K+1), (((Finset.univ.filter (fun x : Qubits (4*r) => sampleOutput K (d.eval x)=some k)).card:ℚ)/(2:ℚ)^(4*r)) =
      (samplerEta K/3)^4*(4:ℚ)^k.val/(k.val.factorial:ℚ) := by
  classical
  let w := Nat.clog 2 (K+1)
  obtain ⟨a,ha,he⟩ := combineCircuit w K
  let d := compose (fourCopies c) a
  refine ⟨d,?_,?_,?_⟩
  · simp only [d,compose_size,fourCopies_size]
    exact Nat.add_le_add_left (ha.trans (combine_cost_bound K hK)) _
  · intro x hx
    simp only [d,compose_eval] at hx
    simpa only [d,compose_eval] using combine_success_bound K _ a he hx
  · intro k
    let f (x : Qubits r) : Option ℕ := natOutput K (c.eval x)
    let P (x : Fin 4 → Qubits r) : Prop := (∀ i, (f (x i)).isSome=true) ∧ ∑ i, (f (x i)).getD 0=k.val
    have hevent : Finset.univ.filter (fun x : Qubits (4*r) => sampleOutput K (d.eval x)=some k) =
        Finset.univ.filter (fun x : Qubits (4*r) => P (fun a => fieldBits x a)) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      simp only [d,compose_eval]
      rw [output_of_combine K _ k a he]
      simp only [fourCopies_eval]
      constructor
      · rintro ⟨hf,hs⟩
        constructor
        · intro i
          exact (natOutput_success K _ (hvalid _)).mpr (hf i)
        · unfold f
          simp only [natOutput_value K _ (hvalid _) (hf _)]
          exact hs
      · rintro ⟨hf,hs⟩
        have hf' (i : Fin 4) : c.eval (fieldBits x i) 0=true := (natOutput_success K _ (hvalid _)).mp (hf i)
        refine ⟨hf',?_⟩
        unfold f at hs
        simp only [natOutput_value K _ (hvalid _) (hf' _)] at hs
        exact hs
    have hcard : Fintype.card (Qubits r) = 2^r := by simp [Qubits,Fintype.card_fun]
    have hlaw' (j : ℕ) (hj : j  ≤  K) :
        (((Finset.univ.filter (fun x : Qubits r => f x=some j)).card:ℚ)/(Fintype.card (Qubits r):ℚ)) =
          samplerEta K/(3*(j.factorial:ℚ)) := by
      have heq : (Finset.univ.filter (fun x : Qubits r => f x=some j)) =
          Finset.univ.filter (fun x : Qubits r => sampleOutput K (c.eval x)=some ⟨j,by omega⟩) := by
        ext x
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,f]
        exact natOutput_some K _ ⟨j,by omega⟩
      rw [heq,hcard,Nat.cast_pow]
      exact hlaw ⟨j,by omega⟩
    rw [hevent,product_count P,show 4*r=r*4 by omega,pow_mul]
    have hprob := ConstOverheadCompile.Main.Supplement.four_factorial_probability K k.val f (samplerEta K) (Nat.le_of_lt_succ k.isLt) hlaw'
    rw [hcard,Nat.cast_pow] at hprob
    exact hprob

end
end PrepareSampler

open QAlgorithms ConstOverheadCompile.Main.Supplement
open AppendixModels in
theorem solution :
    ∃ C : ℕ, ∀ K : ℕ, 1   ≤   K →
      (3 / 4 : ℚ)   ≤   samplerEta K ∧
      ∃ (r : ℕ) (c : BoolCircuit r (1 + Nat.clog 2 (K + 1))),
        r   ≤   C * K * Nat.clog 2 (K + 1) ∧
        c.size   ≤   C * K * Nat.clog 2 (K + 1) ∧
        (∀ x : Qubits r, c.eval x 0 = true → sampleValue K (c.eval x)   ≤   K) ∧
        ∀ k : Fin (K + 1),
          (((Finset.univ.filter (fun x : Qubits r => sampleOutput K (c.eval x) = some k)).card : ℚ) /
            (2 : ℚ) ^ r) = (samplerEta K/3)^4 * (4:ℚ)^k.val/(k.val.factorial:ℚ) := by
  obtain ⟨C,hC⟩ := lemma_19
  refine ⟨4*C+640000000,?_⟩
  intro K hk
  obtain ⟨hη,r,c,hr,hsize,hvalid,hlaw⟩ := hC K hk
  obtain ⟨d,hd,hdvalid,hdlaw⟩ := PrepareSampler.four_sampler_from K hk r c hvalid hlaw
  refine ⟨hη,4*r,d,?_,?_,hdvalid,hdlaw⟩
  · have hh := Nat.mul_le_mul_left 4 hr
    calc
      4*r   ≤   (4*C)*K*Nat.clog 2 (K+1) := by simpa only [Nat.mul_assoc] using hh
      _   ≤   _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · have hh := Nat.mul_le_mul_left 4 hsize
    simp only [Nat.add_mul]
    calc
      d.size   ≤   4*c.size+640000000*K*Nat.clog 2 (K+1) := hd
      _   ≤   4*(C*K*Nat.clog 2 (K+1))+640000000*K*Nat.clog 2 (K+1) := Nat.add_le_add_right hh _
      _ = _ := by ring
