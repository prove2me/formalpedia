-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.gap_tree_boolean_linear
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T21:47:23.196504+00:00
-- url     : https://prove2.me/submissions/807a7140-430d-4f00-abad-8fbdca34f835

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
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
    ∃ d : Circuit n m, d.size  ≤  c.size+((List.ofFn fs).map Formula.cost).sum ∧
      ∀ x : Bits n, ∀ j : Fin m, d.eval x j = (fs j).eval (c.eval x) := by
  obtain ⟨d,outs,hlen,hout,hs,_,heval⟩ :=
    extend_formulas (blank c) c.outputs c.outputs_valid (List.ofFn fs)
  have hlen' : outs.length = m := by simpa using hlen
  let out (j : Fin m) : Nat := outs[j.val]'(by omega)
  let d' : Circuit n m := ⟨d.gates,d.valid,out,fun j => hout _ (List.getElem_mem ..)⟩
  refine ⟨d',?_,?_⟩
  · change d.gates.length  ≤  c.gates.length+_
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

namespace ParityCircuitProof
open WitnessIsolation.AffineCollapse
theorem formula_sum_le {k m : ℕ} (fs : Fin m → Formula k) (B : ℕ)
    (hb : ∀ j, (fs j).cost  ≤  B) :
    ((List.ofFn fs).map Formula.cost).sum  ≤  B*m := by
  have h (l : List (Formula k)) (hl : ∀ a ∈ l, a.cost  ≤  B) :
      (l.map Formula.cost).sum  ≤  B*l.length := by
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

/-! GapArithmetic -/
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
    (geF as bs).eval x = true ↔ evalWord x bs ≤ evalWord x as := by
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
    have hn : ¬evalWord x bs ≤ evalWord x as := fun h => hh (hge.mpr h)
    omega

theorem satSub_length (as bs : List (Formula n)) (h : as.length=bs.length) :
    (satSub as bs).length=as.length := by
  unfold satSub
  rw [List.length_map]
  exact ripple_length _ _ _ (by simpa using h)


theorem ripple_cost (as bs : List (Formula n)) (c : Formula n) (B : Nat)
    (h : as.length=bs.length)
    (ha : ∀ f∈as, f.cost ≤ B) (hb : ∀ f∈bs, f.cost ≤ B) :
    (ripple as bs c).2.cost ≤ c.cost+(4*B+4)*as.length ∧
    ∀ f∈(ripple as bs c).1, f.cost ≤ 8*B+2*(c.cost+(4*B+4)*as.length)+12 := by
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
      have hc : (carryF a b c).cost ≤ c.cost+4*B+4 := by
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
theorem constWord_cost (w v : Nat) : ∀ f∈constWord (n:=n) w v, f.cost ≤ 1 := by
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
    (ha : ∀ f∈as, f.cost ≤ B) (hb : ∀ f∈bs, f.cost ≤ B) :
    ∀ f∈muxWord c as bs, f.cost ≤ 2*c.cost+2*B+4 := by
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
    (h : as.length=bs.length) (ha : ∀ f∈as, f.cost ≤ B) (hb : ∀ f∈bs, f.cost ≤ B) :
    ∀ f∈satSub as bs, f.cost ≤ 40*(B+1)*(as.length+1) := by
  have H : ∀ f∈bs.map Formula.neg, f.cost ≤ B+1 := by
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

/-! GapWords -/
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
    (hb : ∀ a∈l, a.cost ≤ B) (i : Fin w) : (fromList l h i).cost ≤ B :=
  hb _ (List.getElem_mem _)

theorem list_cost (a : Word n w) (B : ℕ) (ha : ∀ i, (a i).cost ≤ B) :
    ∀ f∈List.ofFn a, f.cost ≤ B := by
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
    (compareW a b).eval x=true ↔ value b x ≤ value a x := by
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
  have he : Fin.castLE (by omega : w ≤ w+1) i = Fin.castAdd 1 i := Fin.ext rfl
  rw [he,Fin.addCases_left]

theorem cost_extend (a : Word n w) (B : Nat) (hB : 1 ≤ B)
    (ha : ∀ i, (a i).cost ≤ B) : ∀ i, (extendW a i).cost ≤ B := by
  intro i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simpa [extendW] using ha a
  · simpa [extendW,Formula.cost] using hB

theorem cost_lit (w v : Nat) : ∀ i, (litW (n:=n) w v i).cost ≤ 1 :=
  fromList_cost _ _ _ (constWord_cost _ _)

theorem cost_add (a b : Word n w) (B : Nat) (ha:∀ i,(a i).cost ≤ B) (hb:∀ i,(b i).cost ≤ B) :
    ∀ i, (addW a b i).cost ≤ 40*(B+1)*(w+1) := by
  obtain ⟨_,he⟩ := ripple_cost (List.ofFn a) (List.ofFn b) (.lit false) B
    (by simp) (list_cost a B ha) (list_cost b B hb)
  intro i
  apply fromList_cost
  intro f hf
  have h := he f hf
  simp only [List.length_ofFn,Formula.cost] at h
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem cost_sub (a b : Word n w) (B : Nat) (ha:∀ i,(a i).cost ≤ B) (hb:∀ i,(b i).cost ≤ B) :
    ∀ i, (subW a b i).cost ≤ 40*(B+1)*(w+1) := by
  intro i
  apply fromList_cost
  intro f hf
  simpa using satSub_cost (List.ofFn a) (List.ofFn b) B (by simp) (list_cost a B ha) (list_cost b B hb) f hf

theorem cost_compare (a b : Word n w) (B : Nat) (ha:∀ i,(a i).cost ≤ B) (hb:∀ i,(b i).cost ≤ B) :
    (compareW a b).cost ≤ 10*(B+1)*(w+1) := by
  have hb' : ∀ f∈(List.ofFn b).map Formula.neg, f.cost ≤ B+1 := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact Nat.add_le_add_right (list_cost b B hb g hg) 1
  have he := (ripple_cost (List.ofFn a) ((List.ofFn b).map Formula.neg) (.lit true) (B+1)
      (by simp) (fun f hf => (list_cost a B ha f hf).trans (by omega)) hb').1
  change (compareW a b).cost ≤ _ at he
  simp only [List.length_ofFn,Formula.cost,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem cost_choose (c : Formula n) (a b : Word n w) (B : Nat)
    (hc:c.cost ≤ B) (ha:∀ i,(a i).cost ≤ B) (hb:∀ i,(b i).cost ≤ B) :
    ∀ i, (chooseW c a b i).cost ≤ 4*(B+1) := by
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

/-! GapLayout -/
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
    (hf : ∀ a i, (f a i).cost ≤ B) :
    ∃ c : Circuit n (m*w), c.size ≤ B*(m*w) ∧
      ∀ x a, fieldBits (c.eval x) a=wordFn (f a) x := by
  let fs : Fin (m*w) → Formula n := fun i => f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  obtain ⟨c,hc,he⟩ := compile_formulas (inputCircuit n) fs
  have h := formula_sum_le fs B (by intro i; exact hf _ _)
  refine ⟨c,?_,?_⟩
  · change c.size ≤ 0+_ at hc
    omega
  · intro x a
    funext i
    change c.eval x (finProdFinEquiv (a,i))=_
    rw [he,input_eval]
    simp only [fs,Equiv.symm_apply_apply,wordFn]
end
end GapTreeProof

/-! GapSummaryOps -/
open WitnessIsolation.AffineCollapse ParityCircuitProof
namespace GapTreeProof
noncomputable section
def summaryForms (h : ℕ) : Fin 3 → Word (6*(h+1)) (h+2) :=
  let cL := extendW (fieldWord (0 : Fin 6))
  let fL := extendW (fieldWord (1 : Fin 6))
  let rL := extendW (fieldWord (2 : Fin 6))
  let cR := extendW (fieldWord (3 : Fin 6))
  let fR := extendW (fieldWord (4 : Fin 6))
  let rR := extendW (fieldWord (5 : Fin 6))
  let z := litW (h+2) 0
  let one := litW (h+2) 1
  let half := litW (h+2) (2^h)
  ![addW cL cR,
    chooseW (compareW cL one) fL (chooseW (compareW cR one) (addW half fR) z),
    chooseW (compareW cR one) (addW half rR) rL]
theorem summaryForms_values (h : ℕ) (x : Bits (6*(h+1)))
    (hb : ∀ a : Fin 6, decodeLE (fieldBits x a)  ≤  2^h) :
    let v := fun a : Fin 6 => decodeLE (fieldBits x a)
    value (summaryForms h 0) x = v 0+v 3 ∧
    value (summaryForms h 1) x = (if 1 ≤ v 0 then v 1 else if 1 ≤ v 3 then 2^h+v 4 else 0) ∧
    value (summaryForms h 2) x = (if 1 ≤ v 3 then 2^h+v 5 else v 2) := by
  have hp : 0 < 2^h := Nat.two_pow_pos _
  have hpow : 2^(h+2)=4*2^h := by rw [pow_add]; omega
  dsimp only [summaryForms, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons]
  have hzero : 0 < 2^(h+2) := Nat.two_pow_pos _
  have hone : 1 < 2^(h+2) := by omega
  have hhalf : 2^h < 2^(h+2) := by omega
  have ha (a b : Fin 6) :
      value (addW (extendW (fieldWord a)) (extendW (fieldWord b))) x =
        decodeLE (fieldBits x a)+decodeLE (fieldBits x b) := by
    rw [addW_value,extendW_value,extendW_value,fieldWord_value,fieldWord_value]
    · rw [extendW_value,extendW_value,fieldWord_value,fieldWord_value,hpow]
      have := hb a; have := hb b; omega
  have hs (a : Fin 6) :
      value (addW (litW (h+2) (2^h)) (extendW (fieldWord a))) x =
        2^h+decodeLE (fieldBits x a) := by
    rw [addW_value,litW_value _ _ _ hhalf,extendW_value,fieldWord_value]
    rw [litW_value _ _ _ hhalf,extendW_value,fieldWord_value,hpow]
    have := hb a; omega
  have hc (a : Fin 6) :
      (compareW (extendW (fieldWord a)) (litW (h+2) 1)).eval x=true ↔
      1 ≤ decodeLE (fieldBits x a) := by
    rw [compareW_eval,extendW_value,fieldWord_value,litW_value _ _ _ hone]
  simp only [ha,hs,chooseW_value,hc,extendW_value,fieldWord_value,litW_value _ _ _ hzero]
  trivial


theorem summaryForms_cost (h : ℕ) (a : Fin 3) (i : Fin (h+2)) :
    (summaryForms h a i).cost  ≤  2000*(h+3) := by
  have hv (a : Fin 6) : ∀ i, (extendW (fieldWord (w:=h+1) a) i).cost ≤ 1 :=
    cost_extend _ 1 (by decide) (by intro j; simp [fieldWord,varW,Formula.cost])
  have hl (v : ℕ) : ∀ i, (litW (n:=6*(h+1)) (h+2) v i).cost ≤ 1 := cost_lit _ _
  have ha (a b : Fin 6) := cost_add _ _ 1 (hv a) (hv b)
  have hs (a : Fin 6) := cost_add _ _ 1 (hl (2^h)) (hv a)
  have hc (a : Fin 6) := cost_compare _ _ 1 (hv a) (hl 1)
  have hi (a b : Fin 6) :
      ∀ i, (chooseW (compareW (extendW (fieldWord a)) (litW (h+2) 1))
        (addW (litW (h+2) (2^h)) (extendW (fieldWord b))) (litW (h+2) 0) i).cost ≤ 
        4*(80*(h+3)+1) := by
    apply cost_choose _ _ _ (80*(h+3))
    · exact (hc a).trans (by omega)
    · exact hs b
    · intro i; exact (hl 0 i).trans (by omega)
  fin_cases a
  · exact (ha 0 3 i).trans (by omega)
  · change (chooseW _ _ _ i).cost ≤ _
    apply (cost_choose _ _ _ (4*(80*(h+3)+1)) _ _ _ i).trans (by omega)
    · exact (hc 0).trans (by omega)
    · intro i; exact (hv 1 i).trans (by omega)
    · exact hi 3 4
  · change (chooseW _ _ _ i).cost ≤ _
    apply (cost_choose _ _ _ (80*(h+3)) _ _ _ i).trans (by omega)
    · exact (hc 3).trans (by omega)
    · exact hs 5
    · intro i; exact (hv 2 i).trans (by omega)

theorem summaryCircuit (h : ℕ) :
    ∃ c : Circuit (6*(h+1)) (3*(h+2)),
      c.size ≤ 2000*(h+3)*(3*(h+2)) ∧
      ∀ x a, fieldBits (c.eval x) a=wordFn (summaryForms h a) x :=
  realizeFields _ _ (summaryForms_cost h)

end
end GapTreeProof

/-! GapSemantics -/
namespace GapTreeProof
def before (xs : List Nat) (a : Nat) := xs.filter (fun x => decide (x < a))
def inside (xs : List Nat) (a b : Nat) := xs.filter (fun x => decide (a  ≤  x ∧ x < b))
def after (xs : List Nat) (b : Nat) := xs.filter (fun x => decide (b  ≤  x))

theorem filter_cut (xs : List Nat) (a : Nat) (hs : xs.Pairwise (· < ·)) :
    xs = before xs a ++ after xs a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hs
    by_cases h : x < a
    · simp only [before,after,List.filter_cons,decide_eq_true h,if_true,decide_eq_false_iff_not.mpr
        (show ¬ a  ≤  x by omega),if_false,List.cons_append]
      exact congrArg (List.cons x) (ih ht)
    · have hge : a  ≤  x := by omega
      have hz : before xs a = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have := hx y hy
        simp [show ¬ y < a by omega]
      have ha : after xs a = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        have := hx y hy
        simp [show a  ≤  y by omega]
      unfold before at hz
      unfold after at ha
      simp [before,after,h,hge,hz,ha]

theorem cut_four (xs : List Nat) (a b c : Nat) (hab : a  ≤  b) (hbc : b  ≤  c)
    (hs : xs.Pairwise (· < ·)) :
    xs = before xs a ++ inside xs a b ++ inside xs b c ++ after xs c := by
  have h1 := filter_cut xs a hs
  have h2 := filter_cut (after xs a) b (hs.filter _)
  have h3 := filter_cut (after (after xs a) b) c ((hs.filter _).filter _)
  have h4 : before (after xs a) b = inside xs a b := by
    simp only [before,after,inside,List.filter_filter]
    congr 1
    funext x
    simp [Bool.and_comm]
  have h5 : before (after (after xs a) b) c = inside xs b c := by
    simp only [before,after,inside,List.filter_filter]
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  have h6 : after (after (after xs a) b) c = after xs c := by
    simp only [after,List.filter_filter]
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rw [h2,h4,h3,h5,h6] at h1
  simpa [List.append_assoc] using h1

theorem getElem_cut {xs l r : List Nat} (cut : Nat) (he : xs=l++r)
    (hl : ∀ x ∈ l, x < cut) (hr : ∀ x ∈ r, cut ≤ x)
    (i : Nat) (hi : i < xs.length) : xs[i] < cut ↔ i < l.length := by
  subst xs
  by_cases h : i < l.length
  · rw [List.getElem_append_left h]
    exact iff_of_true (hl _ (List.getElem_mem _)) h
  · have hh : l.length ≤ i := by omega
    rw [List.getElem_append_right hh]
    have hidx : i-l.length < r.length := by simp at hi; omega
    have hx := hr (r[i-l.length]) (List.getElem_mem hidx)
    exact iff_of_false (by omega) h

theorem get_eq_of_list_eq {xs ys : List Nat} (he : xs=ys) (i : Nat) (h : i < xs.length) :
    xs[i] = ys[i]'(by rw [← he]; exact h) := by
  subst ys
  rfl

def gapList (xs : List Nat) (k : Nat) : List (Nat × Nat) := (xs.zip (xs.drop 1)).take k

theorem mem_gapList {xs : List Nat} {k : Nat} {z : Nat × Nat} :
    z ∈ gapList xs k ↔ ∃ (i : Nat) (hi : i+1 < xs.length), i < k ∧
      z=(xs[i]'(by omega), xs[i+1]) := by
  constructor
  · intro hz
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hz
    have hh : i < min k (min xs.length (xs.length-1)) := by
      simpa [gapList,List.length_take,List.length_zip,List.length_drop] using hi
    have hit : i+1 < xs.length := by omega
    refine ⟨i,hit,by omega,?_⟩
    rw [← he]
    simp only [gapList,List.getElem_take,List.getElem_zip,List.getElem_drop]
    simp [Nat.add_comm]
  · rintro ⟨i,hi,hk,rfl⟩
    have h : i < (gapList xs k).length := by
      simp [gapList,List.length_take,List.length_zip,List.length_drop]; omega
    apply List.mem_iff_getElem.mpr
    refine ⟨i,h,?_⟩
    simp only [gapList,List.getElem_take,List.getElem_zip,List.getElem_drop]
    simp [Nat.add_comm]

def gapPred (lo mid hi n : Nat) (z : Nat × Nat) : Bool :=
  decide (lo ≤ z.1 ∧ z.1 < mid ∧ mid ≤ z.2 ∧ z.2 < hi ∧ z.2-z.1 ≤ n)

def candidate (xs : List Nat) (lo mid hi k n : Nat) : Nat :=
  let l := inside xs lo mid
  let r := inside xs mid hi
  if (before xs lo).length+l.length ≤ k then
    match l.getLast?,r.head? with
    | some a,some b => if b-a ≤ n then b-a else 0
    | _,_ => 0
  else 0

theorem gap_find (xs : List Nat) (lo mid hi k n : Nat)
    (hlo : lo ≤ mid) (hhi : mid ≤ hi) (hs : xs.Pairwise (· < ·)) :
    (match (gapList xs k).find? (gapPred lo mid hi n) with
      | none => 0
      | some z => z.2-z.1) = candidate xs lo mid hi k n := by
  classical
  let a := before xs lo
  let l := inside xs lo mid
  let r := inside xs mid hi
  let b := after xs hi
  have he : xs=(a++l)++(r++b) := by
    simpa [a,l,r,b,List.append_assoc] using cut_four xs lo mid hi hlo hhi hs
  have hal : ∀ x ∈ a++l, x < mid := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · have ht := (List.mem_filter.mp hx).2
      have h : x < lo := of_decide_eq_true ht
      omega
    · exact (of_decide_eq_true (List.mem_filter.mp hx).2 : lo ≤ x ∧ x < mid).2
  have hrb : ∀ x ∈ r++b, mid ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact (of_decide_eq_true (List.mem_filter.mp hx).2 : mid ≤ x ∧ x < hi).1
    · have h : hi ≤ x := of_decide_eq_true (List.mem_filter.mp hx).2
      omega
  have ha : ∀ x ∈ a, x < lo := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hb : ∀ x ∈ b, hi ≤ x := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hl : ∀ x ∈ l, lo ≤ x ∧ x < mid := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hr : ∀ x ∈ r, mid ≤ x ∧ x < hi := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hlen : xs.length=a.length+l.length+r.length+b.length := by
    have hh := congrArg List.length he
    simp only [List.length_append] at hh
    omega
  -- Any eligible pair must be the unique boundary between l and r.
  have hmatch (z : Nat×Nat) (hz : z∈gapList xs k) (hp : gapPred lo mid hi n z=true) :
      a.length+l.length ≤ k ∧ l.getLast?=some z.1 ∧ r.head?=some z.2 ∧ z.2-z.1 ≤ n := by
    obtain ⟨i,hii,hik,hz'⟩ := mem_gapList.mp hz
    subst z
    have hpred : lo ≤ xs[i]'(by omega) ∧ xs[i]'(by omega) < mid ∧ mid ≤ xs[i+1] ∧ xs[i+1] < hi ∧
      xs[i+1]-xs[i]'(by omega) ≤ n := of_decide_eq_true hp
    have hi₁ := (getElem_cut mid he hal hrb i (by omega)).mp hpred.2.1
    have hi₂ : ¬i+1 < (a++l).length := by
      intro h; have := (getElem_cut mid he hal hrb (i+1) hii).mpr h
      omega
    simp only [List.length_append] at hi₁ hi₂
    have hirank : i+1=a.length+l.length := by omega
    have hp1 : l≠[] := by
      intro hnil
      have hmem : xs[i]'(by omega) ∈ a := by
        have he' : xs=a++(r++b) := by simpa [hnil] using he
        have hidx : i < a.length := by simp [hnil] at hirank; omega
        have hh : xs[i]'(by omega) = a[i] := by
          rw [get_eq_of_list_eq he' _ _]
          rw [List.getElem_append_left hidx]
        rw [hh]
        exact List.getElem_mem _
      exact (not_lt_of_ge hpred.1) (ha _ hmem)
    have hp2 : r≠[] := by
      intro hnil
      have he' : xs=(a++l)++b := by simpa [hnil] using he
      have hmem : xs[i+1]∈b := by
        have hbidx : i+1-(a++l).length < b.length := by simp [hnil] at hlen; simp [hirank]; omega
        have hh : xs[i+1] = b[i+1-(a++l).length] := by
          rw [get_eq_of_list_eq he' _ _]
          rw [List.getElem_append_right (by simp; omega)]
        rw [hh]
        exact List.getElem_mem _
      exact (not_lt_of_ge (hb _ hmem)) hpred.2.2.2.1
    have hll : 0 < l.length := by by_contra hn; exact hp1 (List.length_eq_zero_iff.mp (by omega))
    have hrr : 0 < r.length := by by_contra hn; exact hp2 (List.length_eq_zero_iff.mp (by omega))
    have hleft : xs[i]'(by omega) = l[l.length-1]'(by omega) := by
      rw [get_eq_of_list_eq he _ _]
      rw [List.getElem_append_left (by simp; omega),List.getElem_append_right (by omega)]
      congr 1
      omega
    have hright : xs[i+1] = r[0]'(by omega) := by
      rw [get_eq_of_list_eq he _ _]
      rw [List.getElem_append_right (by simp; omega)]
      have ht : i+1-(a++l).length=0 := by simp; omega
      rw [List.getElem_append_left (by omega)]
      congr 1
    refine ⟨by omega,?_,?_,hpred.2.2.2.2⟩
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),hleft]
    · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hrr,hright]
  -- Conversely, the eligible boundary pair occurs among the first k gaps.
  have hrev (u v : Nat) (hL : l.getLast?=some u) (hR : r.head?=some v)
      (hk : a.length+l.length ≤ k) (hn : v-u ≤ n) :
      (u,v)∈gapList xs k ∧ gapPred lo mid hi n (u,v)=true := by
    have hll : 0 < l.length := by
      by_contra hh
      have hz : l=[] := List.length_eq_zero_iff.mp (by omega)
      simp [hz] at hL
    have hrr : 0 < r.length := by
      by_contra hh
      have hz : r=[] := List.length_eq_zero_iff.mp (by omega)
      simp [hz] at hR
    let i := a.length+l.length-1
    have hii : i+1 < xs.length := by dsimp [i]; omega
    have hik : i < k := by dsimp [i]; omega
    have hleft : xs[i]'(by omega) = l[l.length-1]'(by omega) := by
      rw [get_eq_of_list_eq he _ _]
      rw [List.getElem_append_left (by simp[i]; omega),List.getElem_append_right (by dsimp[i]; omega)]
      congr 1
      dsimp [i]; omega
    have hright : xs[i+1] = r[0]'(by omega) := by
      rw [get_eq_of_list_eq he _ _]
      rw [List.getElem_append_right (by simp[i]; omega)]
      rw [List.getElem_append_left (by simp[i]; omega)]
      congr 1
      simp [i]; omega
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hL
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hrr,Option.some.injEq] at hR
    have hLu : u∈l := hL ▸ List.getElem_mem _
    have hRv : v∈r := hR ▸ List.getElem_mem _
    refine ⟨mem_gapList.mpr ⟨i,hii,hik,?_⟩,decide_eq_true ⟨(hl _ hLu).1,(hl _ hLu).2,(hr _ hRv).1,(hr _ hRv).2,hn⟩⟩
    rw [hleft,hright,hL,hR]
  cases hf : (gapList xs k).find? (gapPred lo mid hi n) with
  | some z =>
    obtain ⟨hk,hL,hR,hn⟩ := hmatch z (List.mem_of_find?_eq_some hf) (List.find?_some hf)
    unfold candidate
    change z.2-z.1 = (if a.length+l.length ≤ k then _ else 0)
    rw [if_pos hk]
    change _ = (match l.getLast?,r.head? with | some a,some b => if b-a ≤ n then b-a else 0 | _,_ => 0)
    rw [hL,hR]
    simp [hn]
  | none =>
    have hall := List.find?_eq_none.mp hf
    unfold candidate
    change 0 = (if a.length+l.length ≤ k then _ else 0)
    by_cases hk : a.length+l.length ≤ k
    · rw [if_pos hk]
      cases hL : l.getLast? with
      | none => rfl
      | some u =>
        cases hR : r.head? with
        | none => rfl
        | some v =>
          by_cases hn : v-u ≤ n
          · obtain ⟨hmem,hp⟩ := hrev u v hL hR hk hn
            exact False.elim (hall _ hmem hp)
          · simp [hn]
    · simp [hk]
end GapTreeProof

/-! GapNode -/
open GapTreeProof
namespace GapTreeProof

def leaves {M : Nat} (s : Fin M → Bool) : List Nat :=
  0 :: (List.ofFn fun i : Fin M => if s i then some (i.val+1) else none).filterMap id

theorem leaves_sorted {M : Nat} (s : Fin M → Bool) :
    (leaves s).Pairwise (·<·) := by
  unfold leaves
  apply List.pairwise_cons.mpr
  constructor
  · intro x hx
    obtain ⟨o, ho, he⟩ := List.mem_filterMap.mp hx
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ho
    rw [← hi] at he
    by_cases h : s i = true <;> simp [h] at he
    omega
  · let f : Fin M → Option Nat := fun i => if s i then some (i.val+1) else none
    have h : (List.ofFn (id : Fin M → Fin M)).Pairwise (·<·) :=
      List.pairwise_ofFn.mpr fun _ _ h => h
    have hh := h.filterMap f (S:= (·<·)) (by
      intro a b hab u hu v hv
      by_cases ha : s a = true <;> by_cases hb : s b = true <;>
        simp [f,ha,hb] at hu hv
      change a.val < b.val at hab
      omega)
    have he : (List.ofFn (fun i : Fin M => if s i then some (i.val+1) else none)).filterMap id =
        (List.ofFn (id : Fin M → Fin M)).filterMap f := by
      have hm : List.ofFn f = (List.ofFn (id : Fin M → Fin M)).map f := by
        simp [List.map_ofFn,Function.comp_def]
      change (List.ofFn f).filterMap id = _
      rw [hm,List.filterMap_map]
      rfl
    rw [he]
    exact hh

theorem leaves_bound {M : Nat} (s : Fin M → Bool) (x : Nat) (hx : x∈leaves s) : x ≤ M := by
  unfold leaves at hx
  rcases List.mem_cons.mp hx with rfl|hx
  · omega
  · obtain ⟨o,ho,he⟩ := List.mem_filterMap.mp hx
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ho
    rw [← hi] at he
    by_cases h : s i=true <;> simp [h] at he
    have := i.isLt
    omega

theorem dyadic_pred (S t x y n : Nat) (hS : 0 < S) (hxy : x < y) :
    (x/(2*S)=t ∧ y/(2*S)=t ∧ x/S≠y/S ∧ y-x ≤ n) ↔
      (t*(2*S) ≤ x ∧ x < t*(2*S)+S ∧ t*(2*S)+S ≤ y ∧ y < (t+1)*(2*S) ∧ y-x ≤ n) := by
  have h2 : 0 < 2*S := by omega
  have hlow : t*(2*S)=(2*t)*S := by simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  -- Division by S has exactly two possible values in the parent interval.
  have hclass (z : Nat) (hz : z/(2*S)=t) : z/S=2*t ∨ z/S=2*t+1 := by
    have hp := (Nat.div_eq_iff h2).mp hz
    have hmul : t*(2*S)=(2*t)*S := by
      simp [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    have hbeg : 2*t ≤ z/S := (Nat.le_div_iff_mul_le hS).mpr (by rw [←hmul]; exact hp.1)
    have hend : z/S < 2*t+2 := (Nat.div_lt_iff_lt_mul hS).mpr (by
      rw [Nat.add_mul,←hmul]; omega)
    omega
  constructor
  · rintro ⟨hx,hy,hne,hn⟩
    have hxy' := Nat.div_le_div_right (c:=S) hxy.le
    have hx2 := hclass x hx
    have hy2 := hclass y hy
    have hhx : x/S=2*t := by omega
    have hhy : y/S=2*t+1 := by omega
    have hx' := (Nat.div_eq_iff hS).mp hhx
    have hy' := (Nat.div_eq_iff hS).mp hhy
    rw [Nat.add_mul,Nat.one_mul] at hy'
    rw [hlow]
    rw [Nat.add_mul,Nat.one_mul,hlow]
    omega
  · rintro ⟨hlo,hmid,hmiy,hhi,hn⟩
    have hx : x/(2*S)=t := (Nat.div_eq_iff h2).mpr ⟨hlo,by omega⟩
    have hy : y/(2*S)=t := (Nat.div_eq_iff h2).mpr ⟨by omega,by rw [Nat.add_mul,Nat.one_mul] at hhi; omega⟩
    have hx' : x/S=2*t := (Nat.div_eq_iff hS).mpr (by rw [←hlow]; omega)
    have hy' : y/S=2*t+1 := (Nat.div_eq_iff hS).mpr (by
      rw [Nat.add_mul,Nat.one_mul,←hlow]
      rw [Nat.add_mul,Nat.one_mul] at hhi
      omega)
    exact ⟨hx,hy,by omega,hn⟩

def originalPred (h t n : Nat) (z : Nat×Nat) : Bool :=
  decide (0 < h ∧ z.1/2^h=t ∧ z.2/2^h=t ∧ z.1/2^(h-1) ≠ z.2/2^(h-1) ∧ z.2-z.1 ≤ n)

theorem find_congr {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x∈xs, p x=q x) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    simp only [List.find?_cons,ha,ih (fun x hx => h x (by simp [hx]))]

theorem node_semantics {M : Nat} (s : Fin M → Bool) (h t k n : Nat) (hh : 0 < h) :
    (match (gapList (leaves s) k).find? (originalPred h t n) with
      | none => 0
      | some z => z.2-z.1) =
     candidate (leaves s) (t*2^h) (t*2^h+2^(h-1)) ((t+1)*2^h) k n := by
  have hs := leaves_sorted s
  have hpow : 2^h=2*2^(h-1) := by
    conv_lhs => rw [show h=(h-1)+1 by omega,pow_succ]
    rw [Nat.mul_comm]
  have hf : (gapList (leaves s) k).find? (originalPred h t n) =
      (gapList (leaves s) k).find? (gapPred (t*2^h) (t*2^h+2^(h-1)) ((t+1)*2^h) n) := by
    apply find_congr
    intro z hz
    obtain ⟨i,hi,_,rfl⟩ := mem_gapList.mp hz
    have hxy := List.pairwise_iff_getElem.mp hs i (i+1) (by omega) hi (by omega)
    apply Bool.eq_iff_iff.mpr
    simp only [originalPred,gapPred,decide_eq_true_eq,hh,true_and]
    rw [hpow]
    exact dyadic_pred _ _ _ _ _ (Nat.pow_pos (by decide)) hxy
  rw [hf]
  apply gap_find _ _ _ _ _ _ (by omega) _ hs
  rw [Nat.add_mul,Nat.one_mul,hpow]
  omega
end GapTreeProof

/-! GapBits -/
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

/-! GapStats -/
open WitnessIsolation.AffineCollapse ParityCircuitProof
namespace GapTreeProof

def countAt (xs : List Nat) (h t : Nat) := (inside xs (t*2^h) ((t+1)*2^h)).length
def firstAt (xs : List Nat) (h t : Nat) := ((inside xs (t*2^h) ((t+1)*2^h)).head?.map (fun a => a-t*2^h+1)).getD 0
def lastAt (xs : List Nat) (h t : Nat) := ((inside xs (t*2^h) ((t+1)*2^h)).getLast?.map (fun a => a-t*2^h+1)).getD 0
def budgetAt (xs : List Nat) (k h t : Nat) := min (k-(before xs (t*2^h)).length) (2^h)
def gapAt (xs : List Nat) (k n h t : Nat) := candidate xs (t*2^h) (t*2^h+2^(h-1)) ((t+1)*2^h) k n
theorem inside_mem {xs : List Nat} {a b x : Nat} :
    x ∈ inside xs a b ↔ x∈xs ∧ a ≤ x ∧ x < b := by simp [inside]

theorem inside_split (xs : List Nat) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c)
    (hs : xs.Pairwise (·<·)) :
    inside xs a c = inside xs a b ++ inside xs b c := by
  have h := filter_cut (inside xs a c) b (hs.filter _)
  have hl : before (inside xs a c) b = inside xs a b := by
    simp only [before,inside,List.filter_filter]
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  have hr : after (inside xs a c) b = inside xs b c := by
    simp only [after,inside,List.filter_filter]
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rwa [hl,hr] at h

theorem before_split (xs : List Nat) (a b : Nat) (hab : a ≤ b)
    (hs : xs.Pairwise (·<·)) : before xs b = before xs a ++ inside xs a b := by
  have h := filter_cut (before xs b) a (hs.filter _)
  have hl : before (before xs b) a = before xs a := by
    simp only [before,List.filter_filter]
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  have hr : after (before xs b) a = inside xs a b := by
    simp only [after,before,inside,List.filter_filter]
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp
  rwa [hl,hr] at h

theorem inside_len (xs : List Nat) (a b : Nat) (hs : xs.Pairwise (·<·)) :
    (inside xs a b).length  ≤  b-a := by
  have hn := (hs.filter (fun x => decide (a ≤ x ∧ x < b))).imp (fun h => Nat.ne_of_lt h)
  have hsub : inside xs a b ⊆ (List.range (b-a)).map (a+·) := by
    intro x hx
    obtain ⟨_,ha,hb⟩ := inside_mem.mp hx
    apply List.mem_map.mpr
    exact ⟨x-a,List.mem_range.mpr (by omega),by omega⟩
  have hh := List.Nodup.length_le_of_subset hn hsub
  change (inside xs a b).length  ≤  _ at hh
  simpa only [List.length_map,List.length_range] using hh

theorem count_bound (xs : List Nat) (h t : Nat) (hs : xs.Pairwise (·<·)) :
    countAt xs h t  ≤  2^h := by
  unfold countAt
  have he := inside_len xs (t*2^h) ((t+1)*2^h) hs
  rw [Nat.add_mul,Nat.one_mul] at he ⊢
  simpa only [Nat.add_sub_cancel_left] using he

theorem head_mem {xs : List Nat} {a : Nat} (h : xs.head?=some a) : a∈xs := by
  cases xs <;> simp_all
theorem last_mem {xs : List Nat} {a : Nat} (h : xs.getLast?=some a) : a∈xs := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    cases bs with
    | nil => simp_all
    | cons c cs => exact List.mem_cons_of_mem _ (ih h)

theorem first_bound (xs : List Nat) (h t : Nat) : firstAt xs h t  ≤  2^h := by
  unfold firstAt
  cases he : (inside xs (t*2^h) ((t+1)*2^h)).head? with
  | none => simp
  | some a =>
    have hm := head_mem he
    obtain ⟨_,ha,hb⟩ := inside_mem.mp hm
    rw [Nat.add_mul,Nat.one_mul] at hb
    simp
    omega

theorem last_bound (xs : List Nat) (h t : Nat) : lastAt xs h t  ≤  2^h := by
  unfold lastAt
  cases he : (inside xs (t*2^h) ((t+1)*2^h)).getLast? with
  | none => simp
  | some a =>
    have hm := last_mem he
    obtain ⟨_,ha,hb⟩ := inside_mem.mp hm
    rw [Nat.add_mul,Nat.one_mul] at hb
    simp
    omega

theorem child_intervals (h t : Nat) :
    (t*2^(h+1)=(2*t)*2^h) ∧
    ((2*t+1)*2^h=t*2^(h+1)+2^h) ∧
    ((t+1)*2^(h+1)=(2*t+1+1)*2^h) := by
  simp only [pow_succ,Nat.add_mul,Nat.one_mul]
  constructor
  · ring
  constructor <;> ring

theorem stats_split (xs : List Nat) (h t : Nat) (hs : xs.Pairwise (·<·)) :
    inside xs (t*2^(h+1)) ((t+1)*2^(h+1)) =
      inside xs ((2*t)*2^h) ((2*t+1)*2^h) ++ inside xs ((2*t+1)*2^h) ((2*t+1+1)*2^h) := by
  obtain ⟨ha,hb,hc⟩ := child_intervals h t
  rw [ha,hc]
  exact inside_split xs _ _ _ (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)) hs

theorem count_combine (xs : List Nat) (h t : Nat) (hs : xs.Pairwise (·<·)) :
    countAt xs (h+1) t = countAt xs h (2*t)+countAt xs h (2*t+1) := by
  simp only [countAt,stats_split xs h t hs,List.length_append]

theorem first_combine (xs : List Nat) (h t : Nat) (hs : xs.Pairwise (·<·)) :
    firstAt xs (h+1) t =
      if 1 ≤ countAt xs h (2*t) then firstAt xs h (2*t)
      else if 1 ≤ countAt xs h (2*t+1) then 2^h+firstAt xs h (2*t+1) else 0 := by
  obtain ⟨ha,hb,hc⟩ := child_intervals h t
  unfold firstAt countAt
  rw [stats_split xs h t hs]
  let L := inside xs ((2*t)*2^h) ((2*t+1)*2^h)
  let R := inside xs ((2*t+1)*2^h) ((2*t+1+1)*2^h)
  change ((L++R).head?.map _).getD 0 =
    if 1 ≤ L.length then (L.head?.map _).getD 0 else
      if 1 ≤ R.length then 2^h+(R.head?.map _).getD 0 else 0
  cases hL : L with
  | cons a as => simp [ha]
  | nil =>
    cases hR : R with
    | nil => simp
    | cons a as =>
      have hm : a∈R := by simp [hR]
      obtain ⟨_,hm,_⟩ := inside_mem.mp hm
      rw [hb] at hm
      have hlow : t*2^(h+1) + 2^h  ≤  a := hm
      simp
      rw [hb]
      generalize t*2^(h+1)=lo at hlow ⊢
      generalize 2^h=half at hlow ⊢
      omega

theorem last_combine (xs : List Nat) (h t : Nat) (hs : xs.Pairwise (·<·)) :
    lastAt xs (h+1) t =
      if 1 ≤ countAt xs h (2*t+1) then 2^h+lastAt xs h (2*t+1) else lastAt xs h (2*t) := by
  obtain ⟨ha,hb,hc⟩ := child_intervals h t
  unfold lastAt countAt
  rw [stats_split xs h t hs]
  let L := inside xs ((2*t)*2^h) ((2*t+1)*2^h)
  let R := inside xs ((2*t+1)*2^h) ((2*t+1+1)*2^h)
  change ((L++R).getLast?.map _).getD 0 =
    if 1 ≤ R.length then 2^h+(R.getLast?.map _).getD 0 else (L.getLast?.map _).getD 0
  cases hR : R with
  | nil => simp [ha]
  | cons a as =>
    rw [List.getLast?_append]
    simp only [List.length_cons, Nat.le_add_left,if_true]
    cases he : (a::as).getLast? with
    | none => simp at he
    | some b =>
      have hm : b∈R := by rw [hR]; exact last_mem he
      obtain ⟨_,hm,_⟩ := inside_mem.mp hm
      rw [hb] at hm
      have hlow : t*2^(h+1) + 2^h  ≤  b := hm
      simp [he]
      rw [hb]
      generalize t*2^(h+1)=lo at hlow ⊢
      generalize 2^h=half at hlow ⊢
      omega


theorem budget_left (xs : List Nat) (k h t : Nat) :
    budgetAt xs k h (2*t)=min (budgetAt xs k (h+1) t) (2^h) := by
  obtain ⟨ha,_,_⟩ := child_intervals h t
  unfold budgetAt
  rw [ha,pow_succ]
  omega

theorem budget_right (xs : List Nat) (k h t : Nat) (hs : xs.Pairwise (·<·)) :
    budgetAt xs k h (2*t+1)=min (budgetAt xs k (h+1) t-countAt xs h (2*t)) (2^h) := by
  obtain ⟨ha,hb,hc⟩ := child_intervals h t
  have he := before_split xs ((2*t)*2^h) ((2*t+1)*2^h)
    (Nat.mul_le_mul_right _ (by omega)) hs
  have hbnd := count_bound xs h (2*t) hs
  unfold budgetAt countAt at *
  rw [he,List.length_append,ha,pow_succ]
  omega

theorem gap_combine (xs : List Nat) (k n h t : Nat) (hs : xs.Pairwise (·<·)) :
    gapAt xs k n (h+1) t =
      let d := 2^h+firstAt xs h (2*t+1)-lastAt xs h (2*t)
      if 1 ≤ countAt xs h (2*t) ∧ 1 ≤ countAt xs h (2*t+1) ∧
        countAt xs h (2*t) ≤ budgetAt xs k (h+1) t ∧ d ≤ n then d else 0 := by
  obtain ⟨ha,hb,hc⟩ := child_intervals h t
  have hcnt := count_bound xs h (2*t) hs
  unfold gapAt candidate countAt firstAt lastAt budgetAt at *
  simp only [Nat.add_sub_cancel]
  rw [←hb,ha,hc]
  let L := inside xs ((2*t)*2^h) ((2*t+1)*2^h)
  let R := inside xs ((2*t+1)*2^h) ((2*t+1+1)*2^h)
  change (if (before xs ((2*t)*2^h)).length+L.length ≤ k then
    match L.getLast?,R.head? with
    | some a,some b => if b-a ≤ n then b-a else 0
    | _,_ => 0 else 0) =
    (if 1 ≤ L.length ∧ 1 ≤ R.length ∧ L.length ≤ min (k-(before xs ((2*t)*2^h)).length) (2^(h+1)) ∧
        2^h+(R.head?.map (fun b => b-(2*t+1)*2^h+1)).getD 0-(L.getLast?.map (fun a => a-(2*t)*2^h+1)).getD 0 ≤ n then
        2^h+(R.head?.map (fun b => b-(2*t+1)*2^h+1)).getD 0-(L.getLast?.map (fun a => a-(2*t)*2^h+1)).getD 0 else 0)
  have hL : L.length ≤ 2^h := hcnt
  cases hl : L.getLast? with
  | none =>
    have hnil : L=[] := by simpa using hl
    simp [hnil]
  | some a =>
    cases hr : R.head? with
    | none =>
      have hnil : R=[] := by simpa using hr
      simp [hnil]
    | some b =>
      have ham := inside_mem.mp (last_mem hl)
      have hbm := inside_mem.mp (head_mem hr)
      have hLpos : 1 ≤ L.length := by
        cases hL' : L with
        | nil => simp [hL'] at hl
        | cons x xs => simp
      have hRpos : 1 ≤ R.length := by
        cases hR' : R with
        | nil => simp [hR'] at hr
        | cons x xs => simp
      have he : 2^h+(b-(2*t+1)*2^h+1)-(a-(2*t)*2^h+1)=b-a := by
        have hmid : (2*t+1)*2^h=(2*t)*2^h+2^h := by ring
        rw [hmid] at hbm ⊢
        omega
      have hp : ((before xs ((2*t)*2^h)).length+L.length ≤ k) ↔
        L.length ≤ min (k-(before xs ((2*t)*2^h)).length) (2^(h+1)) := by
        rw [pow_succ]
        omega
      simp only [hl,hr,Option.map_some,Option.getD_some,hLpos,hRpos,true_and,he,hp]
      by_cases hh : L.length ≤ min (k-(before xs ((2*t)*2^h)).length) (2^(h+1)) <;> simp [hh]

theorem gap_bound (xs : List Nat) (k n h t : Nat) (hs : xs.Pairwise (·<·)) :
    gapAt xs k n (h+1) t < 2^(h+1) := by
  rw [gap_combine xs k n h t hs]
  dsimp only
  have hF := first_bound xs h (2*t+1)
  have hL := last_bound xs h (2*t)
  have hpos : 0 < 2^(h+1) := Nat.two_pow_pos _
  split
  · rename_i hg
    have hl : 1 ≤ lastAt xs h (2*t) := by
      unfold lastAt
      cases he : (inside xs ((2*t)*2^h) ((2*t+1)*2^h)).getLast? with
      | none =>
        have hz : inside xs ((2*t)*2^h) ((2*t+1)*2^h)=[] := by simpa using he
        have hc := hg.1
        unfold countAt at hc
        rw [hz] at hc
        simp at hc
      | some a => simp
    rw [pow_succ]
    omega
  · exact hpos

theorem inside_single (xs : List Nat) (t : Nat) (hs : xs.Pairwise (·<·)) :
    inside xs t (t+1)=if t∈xs then [t] else [] := by
  induction xs with
  | nil => simp [inside]
  | cons a as ih =>
    obtain ⟨ha,htail⟩ := List.pairwise_cons.mp hs
    by_cases h : a=t
    · subst a
      have hn : t∉as := fun hm => Nat.lt_irrefl _ (ha _ hm)
      have hrec := ih htail
      simp only [hn,if_false] at hrec
      simp only [inside] at hrec ⊢
      simp [show t < t+1 by omega]
      intro b hb _
      exact ha b hb
    · have hnot : ¬(t ≤ a ∧ a < t+1) := by omega
      simp only [inside,List.filter_cons,decide_eq_false_iff_not.mpr hnot,Bool.false_eq_true,if_false]
      have hrec := ih htail
      simpa [inside,h,Ne.symm h] using hrec

theorem base_stats (xs : List Nat) (t : Nat) (hs : xs.Pairwise (·<·)) :
    countAt xs 0 t = (if t∈xs then 1 else 0) ∧
    firstAt xs 0 t = (if t∈xs then 1 else 0) ∧
    lastAt xs 0 t = (if t∈xs then 1 else 0) := by
  simp only [countAt,firstAt,lastAt,pow_zero,Nat.mul_one,inside_single xs t hs]
  by_cases h : t∈xs <;> simp [h]

theorem leaf_mem {M : Nat} (s : Fin M → Bool) (t : Nat) :
    t∈leaves s ↔ t=0 ∨ ∃ i : Fin M, t=i.val+1 ∧ s i=true := by
  unfold leaves
  simp only [List.mem_cons,List.mem_filterMap,List.mem_ofFn,id_eq]
  constructor
  · rintro (h|⟨o,⟨i,hi⟩,he⟩)
    · exact Or.inl h
    · rw [←hi] at he
      by_cases hs : s i=true
      · simp [hs] at he
        exact Or.inr ⟨i,he.symm,hs⟩
      · simp [hs] at he
  · rintro (h|⟨i,rfl,hi⟩)
    · exact Or.inl h
    · exact Or.inr ⟨some (i.val+1),⟨i,by simp [hi]⟩,rfl⟩

end GapTreeProof

/-! GapSchedule -/
open WitnessIsolation.AffineCollapse ParityCircuitProof
namespace GapTreeProof
noncomputable section
variable {n : ℕ} {I : Type} [Fintype I]
def enc (f : I → Bool) : Bits (Fintype.card I) := f ∘ (Fintype.equivFin I).symm
def dec (f : Bits (Fintype.card I)) : I → Bool := f ∘ Fintype.equivFin I
@[simp] theorem dec_enc (f : I → Bool) : dec (enc f) = f := by funext i; simp [dec,enc,Function.comp_def]
@[simp] theorem enc_dec (f : Bits (Fintype.card I)) : enc (dec f) = f := by funext i; simp [dec,enc,Function.comp_def]
def Realizes (F : Bits n → I → Bool) (S : Set I) (B : ℕ) : Prop :=
  ∃ c : Circuit n (Fintype.card I), c.size  ≤  B ∧ ∀ x i, i ∈ S → dec (c.eval x) i = F x i
theorem realize_init (F : Bits n → I → Bool) (S : Set I) (f : I → Formula n)
    (hf : ∀ i, (f i).cost  ≤  1) (he : ∀ x i, i∈S → (f i).eval x=F x i)
    : Realizes F S (Fintype.card I) := by
  let fs : Fin (Fintype.card I) → Formula n := f ∘ (Fintype.equivFin I).symm
  obtain ⟨c,hc,hev⟩ := compile_formulas (inputCircuit n) fs
  refine ⟨c,?_,?_⟩
  · have h := formula_sum_le fs 1 (by intro j; exact hf _)
    change c.size ≤ 0+_ at hc
    omega
  · intro x i hi
    simp only [dec,Function.comp_def,hev,input_eval,fs,Equiv.symm_apply_apply]
    exact he x i hi

theorem realize_empty (F : Bits n → I → Bool) (q : Fin n) :
    Realizes F ∅ 0 := by
  refine ⟨wireCircuit (fun _ => q),by simp,?_⟩
  simp

theorem realize_update (F : Bits n → I → Bool) (S : Set I) (B : ℕ)
    (hS : Realizes F S B) {a b : ℕ} (read : Fin a → I) (write : Fin b → I)
    (hr : ∀ j, read j ∈ S) (d : Circuit a b) (hd : ∀ x j, d.eval (F x ∘ read) j = F x (write j)) :
    Realizes F (S ∪ Set.range write) (B+d.size) := by
  classical
  obtain ⟨c,hc,he⟩ := hS
  let pick : Fin a → Fin (Fintype.card I) := fun j => Fintype.equivFin I (read j)
  let e := compose (wireCircuit pick) d
  let out : Fin (Fintype.card I) → Fin (Fintype.card I+b) := fun i =>
    if h : ∃ j, write j = (Fintype.equivFin I).symm i then Fin.natAdd _ h.choose
    else Fin.castAdd b i
  refine ⟨compose c (compose (retainInput e) (wireCircuit out)),?_,?_⟩
  · simp [compose_size,e]; omega
  · intro x i hi
    have hinput : c.eval x ∘ pick = F x ∘ read := by
      funext j; exact he x (read j) (hr j)
    simp only [dec,Function.comp_def,compose_eval,wire_eval,retain_eval]
    change pairBits (c.eval x) (e.eval (c.eval x)) (out (Fintype.equivFin I i)) = F x i
    unfold out
    simp only [Equiv.symm_apply_apply]
    split
    · rename_i h
      rw [pair_right]
      simp only [e,compose_eval,wire_eval]
      rw [hinput,hd,h.choose_spec]
    · rename_i h
      rw [pair_left]
      exact he x i (hi.resolve_right (by simpa [Set.mem_range] using h))


theorem realize_mono (F : Bits n → I → Bool) {S T : Set I} {B D : ℕ}
    (h : Realizes F S B) (hT : T ⊆ S) (hB : B ≤ D) : Realizes F T D := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc.trans hB,fun x i hi => he x i (hT hi)⟩

theorem realize_init_input (F : Bits n → I → Bool) (S : Set I)
    (read : I → Fin (n+2)) (he : ∀ x i, i∈S →
       pairBits x (![(false : Bool), true]) (read i)=F x i) :
    Realizes F S 2 := by
  let fs : Fin 2 → Formula n := ![.lit false,.lit true]
  obtain ⟨c,hc,hcE⟩ := compile_formulas (inputCircuit n) fs
  have hs : c.size ≤ 2 := by
    change c.size ≤ 0+_ at hc
    have hh := formula_sum_le fs 1 (by intro j; fin_cases j <;> rfl)
    omega
  have hce (x : Bits n) : c.eval x = ![false,true] := by
    funext j
    rw [hcE,input_eval]
    fin_cases j <;> rfl
  refine ⟨compose (retainInput c) (wireCircuit (read ∘ (Fintype.equivFin I).symm)),by simpa [compose_size] using hs,?_⟩
  intro x i hi
  simp only [dec,Function.comp_def,compose_eval,retain_eval,wire_eval,Equiv.symm_apply_apply]
  rw [hce]
  exact he x i hi

theorem realize_many (F : Bits n → I → Bool) (S : Set I) (B : ℕ)
    (hs : Realizes F S B) {a b L D : ℕ}
    (read : Fin L → Fin a → I) (write : Fin L → Fin b → I)
    (hr : ∀ t j, read t j ∈ S)
    (hd : ∀ t, ∃ d : Circuit a b, d.size ≤ D ∧
      ∀ x j, d.eval (F x ∘ read t) j = F x (write t j)) :
    Realizes F (S ∪ {i | ∃ t j, write t j=i}) (B+L*D) := by
  classical
  let T (l : Finset (Fin L)) : Set I := S ∪ {i | ∃ t∈l, ∃ j, write t j=i}
  have H (l : Finset (Fin L)) : Realizes F (T l) (B+l.card*D) := by
    induction l using Finset.induction_on with
    | empty => simpa [T] using hs
    | @insert t l ht ih =>
      obtain ⟨d,hds,hde⟩ := hd t
      have h := realize_update F (T l) _ ih (read t) (write t)
        (fun j => Or.inl (hr t j)) d hde
      apply realize_mono F h
      · intro i hi
        rcases hi with hi|⟨u,hu,j,hj⟩
        · exact Or.inl (Or.inl hi)
        · rcases Finset.mem_insert.mp hu with rfl|hu
          · exact Or.inr ⟨j,hj⟩
          · exact Or.inl (Or.inr ⟨u,hu,j,hj⟩)
      · rw [Finset.card_insert_of_notMem ht,Nat.add_mul]
        omega
  simpa [T] using H Finset.univ

end
end GapTreeProof

/-! GapDownOps -/
open WitnessIsolation.AffineCollapse ParityCircuitProof
namespace GapTreeProof
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def minW {n w : ℕ} (a b : Word n w) : Word n w := chooseW (compareW a b) b a
theorem minW_value {n w : ℕ} (a b : Word n w) (x : Bits n) :
    value (minW a b) x = min (value a x) (value b x) := by
  rw [minW,chooseW_value]
  by_cases h : value b x ≤ value a x
  · rw [if_pos ((compareW_eval a b x).mpr h),Nat.min_eq_right h]
  · have hn : (compareW a b).eval x≠true := fun he => h ((compareW_eval a b x).mp he)
    simp [hn,Nat.min_eq_left (by omega : value a x ≤ value b x)]

def downForms (h n : ℕ) : Fin 3 → Word (5*(h+2)) (h+2) :=
  let q := fieldWord (0 : Fin 5)
  let cL := fieldWord (1 : Fin 5)
  let cR := fieldWord (2 : Fin 5)
  let rL := fieldWord (3 : Fin 5)
  let fR := fieldWord (4 : Fin 5)
  let half := litW (h+2) (2^h)
  let one := litW (h+2) 1
  let z := litW (h+2) 0
  let d := subW (addW half fR) rL
  let lim := litW (h+2) (min n (2^(h+1)))
  let good := Formula.and (Formula.and (compareW cL one) (compareW cR one))
    (Formula.and (compareW q cL) (compareW lim d))
  ![minW q half, minW (subW q cL) half, chooseW good d z]

theorem downForms_values (h n : ℕ) (x : Bits (5*(h+2)))
    (hb : ∀ a : Fin 5, a≠0 → decodeLE (fieldBits x a)  ≤  2^h) :
    let v := fun a : Fin 5 => decodeLE (fieldBits x a)
    let d := 2^h+v 4-v 3
    value (downForms h n 0) x = min (v 0) (2^h) ∧
    value (downForms h n 1) x = min (v 0-v 1) (2^h) ∧
    value (downForms h n 2) x =
      if 1 ≤ v 1 ∧ 1 ≤ v 2 ∧ v 1 ≤ v 0 ∧ d ≤ n then d else 0 := by
  have hp : 0 < 2^h := Nat.two_pow_pos _
  have hpow : 2^(h+2)=4*2^h := by rw [pow_add]; omega
  have hzero : 0 < 2^(h+2) := Nat.two_pow_pos _
  have hone : 1 < 2^(h+2) := by omega
  have hhalf : 2^h < 2^(h+2) := by omega
  have hf := hb 4 (by decide)
  have hlim : min n (2^(h+1)) < 2^(h+2) := by
    rw [hpow]
    have := Nat.min_le_right n (2^(h+1))
    rw [pow_succ] at this
    omega
  have ha : value (addW (litW (h+2) (2^h)) (fieldWord (4 : Fin 5))) x =
      2^h+decodeLE (fieldBits x 4) := by
    rw [addW_value,litW_value _ _ _ hhalf,fieldWord_value]
    rw [litW_value _ _ _ hhalf,fieldWord_value,hpow]
    omega
  dsimp only [downForms,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  simp only [Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons]
  simp only [minW_value,subW_value,fieldWord_value,litW_value _ _ _ hhalf,chooseW_value,
    Formula.eval, Bool.and_eq_true,compareW_eval,litW_value _ _ _ hone,litW_value _ _ _ hlim,
    litW_value _ _ _ hzero,ha]
  have hd : 2^h+decodeLE (fieldBits x 4)-decodeLE (fieldBits x 3) ≤ 2^(h+1) := by rw [pow_succ]; omega
  simp only [le_min_iff]
  have he : ((1 ≤ decodeLE (fieldBits x 1) ∧ 1 ≤ decodeLE (fieldBits x 2)) ∧
      decodeLE (fieldBits x 1) ≤ decodeLE (fieldBits x 0) ∧
      (2^h+decodeLE (fieldBits x 4)-decodeLE (fieldBits x 3) ≤ n ∧
       2^h+decodeLE (fieldBits x 4)-decodeLE (fieldBits x 3) ≤ 2^(h+1))) ↔
      (1 ≤ decodeLE (fieldBits x 1) ∧ 1 ≤ decodeLE (fieldBits x 2) ∧
      decodeLE (fieldBits x 1) ≤ decodeLE (fieldBits x 0) ∧
      2^h+decodeLE (fieldBits x 4)-decodeLE (fieldBits x 3) ≤ n) := by tauto
  simp only [true_and]
  exact if_congr he rfl rfl

private theorem four_bound (E : ℕ) : E ≤ 4*E+3 := by omega
private theorem four_one (E : ℕ) : 1 ≤ 4*E+3 := by omega

theorem downForms_cost (h n : ℕ) (a : Fin 3) (i : Fin (h+2)) :
    (downForms h n a i).cost ≤ 10000000*(h+3)^3 := by
  let w := h+2
  let B := 80*(h+3)
  let D := 40*(B+1)*(h+3)
  let E := 10*(D+1)*(h+3)
  have hv (a : Fin 5) : ∀ i, (fieldWord (w:=w) a i).cost ≤ 1 := by intro j; simp [fieldWord,varW,Formula.cost]
  have hl (v : ℕ) : ∀ i, (litW (n:=5*w) w v i).cost ≤ 1 := cost_lit _ _
  have ha := cost_add _ _ 1 (hl (2^h)) (hv 4)
  have ht := cost_sub _ _ 1 (hv 0) (hv 1)
  have hd := cost_sub (addW (litW w (2^h)) (fieldWord (4 : Fin 5))) (fieldWord 3) B
    (by exact ha) (fun j => (hv 3 j).trans (by dsimp [B]; omega))
  have hsmall (a : Fin 5) : (compareW (fieldWord (w:=w) a) (litW w 1)).cost ≤ B := by
    have hh := cost_compare _ _ 1 (hv a) (hl 1)
    dsimp [B,w] at *; omega
  have hcomp := cost_compare (fieldWord (w:=w) (0 : Fin 5)) (fieldWord 1) 1 (hv 0) (hv 1)
  have hlarge := cost_compare (litW (n:=5*w) w (min n (2^(h+1))))
    (subW (addW (litW w (2^h)) (fieldWord (4 : Fin 5))) (fieldWord 3)) D
    (fun j => (hl _ j).trans (by dsimp [D,B]; ring_nf; omega)) (by exact hd)
  have hBD : B ≤ D := by dsimp [D,B]; ring_nf; omega
  have hDE : D ≤ E := by dsimp [E,D,B]; ring_nf; omega
  have hE : 4*(4*E+4) ≤ 10000000*(h+3)^3 := by dsimp [E,D,B]; ring_nf; omega
  have hmin (a b : Word (5*w) w) (A : ℕ) (ha : ∀ j,(a j).cost ≤ A) (hb : ∀ j,(b j).cost ≤ A) :
      ∀ j,(minW a b j).cost ≤ 4*(10*(A+1)*(h+3)+1) := by
    intro j
    apply cost_choose _ _ _ (10*(A+1)*(h+3))
    · exact cost_compare _ _ A ha hb
    · intro k; exact (hb k).trans (by ring_nf; omega)
    · intro k; exact (ha k).trans (by ring_nf; omega)
  fin_cases a
  · have hh := hmin _ _ 1 (hv 0) (hl (2^h)) i
    exact hh.trans (by ring_nf; omega)
  · have hh := hmin _ _ B (by exact ht) (fun j => (hl (2^h) j).trans (by dsimp [B]; omega)) i
    exact hh.trans (by dsimp [B]; ring_nf; omega)
  · change (chooseW _ _ _ i).cost ≤ _
    apply (cost_choose _ _ _ (4*E+3) _ _ _ i).trans hE
    · simp only [Formula.cost]
      have h1 := hsmall 1
      have h2 := hsmall 2
      dsimp [w] at h1 h2 hcomp hlarge ⊢
      have h3 : 20*(h+3) ≤ E := by dsimp [E,D,B]; ring_nf; omega
      have h4 : (compareW (litW (h+2) (min n (2^(h+1)))) (subW (addW (litW (h+2) (2^h)) (fieldWord (4 : Fin 5))) (fieldWord 3))).cost ≤ E := hlarge
      have hBE : B ≤ E := hBD.trans hDE
      omega
    · intro j; have hj : (subW (addW (litW w (2^h)) (fieldWord (4 : Fin 5))) (fieldWord 3) j).cost ≤ D := hd j
      exact hj.trans (hDE.trans (four_bound E))
    · intro j; exact (hl 0 j).trans (four_one E)

theorem downCircuit (h n : ℕ) :
    ∃ c : Circuit (5*(h+2)) (3*(h+2)),
      c.size ≤ 10000000*(h+3)^3*(3*(h+2)) ∧
      ∀ x a, fieldBits (c.eval x) a=wordFn (downForms h n a) x :=
  realizeFields _ _ (downForms_cost h n)

end
end GapTreeProof

/-! GapKeys -/
open WitnessIsolation.AffineCollapse ParityCircuitProof
namespace GapTreeProof
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
abbrev Key (R M : ℕ) := Fin (R+M) ⊕ (Bool ⊕ (Fin (R+1) × Fin (2^R) × Fin 5 × Fin (R+1)))
def inputKey {R M : ℕ} (i : Fin (R+M)) : Key R M := .inl i
def constKey {R M : ℕ} (b : Bool) : Key R M := .inr (.inl b)
def nodeKey {R M : ℕ} (h t : ℕ) (a : Fin 5) (j : ℕ) : Key R M :=
  .inr (.inr (⟨h%(R+1),Nat.mod_lt _ (by omega)⟩,
    ⟨t%2^R,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,a,
    ⟨j%(R+1),Nat.mod_lt _ (by omega)⟩))

def rawS {R M : ℕ} (x : Bits (R+M)) : Bits M := fun i => x (Fin.natAdd R i)
def rawK {R M : ℕ} (x : Bits (R+M)) : ℕ := decodeLE (fun i : Fin R => x (Fin.castAdd M i.rev))

theorem rawK_bound {R M : ℕ} (x : Bits (R+M)) : rawK x < 2^R := decodeLE_bound _

def valAt (xs : List Nat) (k n h t : ℕ) (a : Fin 5) : ℕ :=
  ![countAt xs h t,firstAt xs h t,lastAt xs h t,budgetAt xs k h t,gapAt xs k n h t] a

def model {R M : ℕ} (n : ℕ) (x : Bits (R+M)) : Key R M → Bool
  | .inl i => x i
  | .inr (.inl b) => b
  | .inr (.inr (h,t,a,j)) => natBit (valAt (leaves (rawS x)) (rawK x) n h.val t.val a) j.val

@[simp] theorem model_input {R M : ℕ} (n : ℕ) (x : Bits (R+M)) (i : Fin (R+M)) :
    model n x (inputKey (R:=R) (M:=M) i)=x i := rfl
@[simp] theorem model_const {R M : ℕ} (n : ℕ) (x : Bits (R+M)) (b : Bool) :
    model n x (constKey (R:=R) (M:=M) b)=b := rfl
theorem model_node {R M : ℕ} (n : ℕ) (x : Bits (R+M)) (h t : ℕ) (a : Fin 5) (j : ℕ)
    (hh : h ≤ R) (ht : t < 2^R) (hj : j ≤ R) :
    model n x (nodeKey (R:=R) (M:=M) h t a j)=
      natBit (valAt (leaves (rawS x)) (rawK x) n h t a) j := by
  simp [model,nodeKey,Nat.mod_eq_of_lt (show h < R+1 by omega),Nat.mod_eq_of_lt ht,
    Nat.mod_eq_of_lt (show j < R+1 by omega)]

theorem pow_le_root (R h : ℕ) : 2^(R-h) ≤ 2^R :=
  Nat.pow_le_pow_right (by decide) (by omega)
theorem child_count (R h : ℕ) (hh : h < R) : 2^(R-h)=2*2^(R-(h+1)) := by
  rw [show R-h=R-(h+1)+1 by omega,pow_succ,Nat.mul_comm]
theorem child_lt (R h t : ℕ) (hh : h < R) (ht : t < 2^(R-(h+1))) :
    2*t < 2^(R-h) ∧ 2*t+1 < 2^(R-h) := by rw [child_count R h hh]; omega
theorem field_bound (xs : List Nat) (k n h t : ℕ) (hs : xs.Pairwise (·<·)) (a : Fin 5)
    (ha : a.val < 3) : valAt xs k n h t a ≤ 2^h := by
  fin_cases a
  · exact count_bound xs h t hs
  · exact first_bound xs h t
  · exact last_bound xs h t
  · simp at ha
  · simp at ha

def baseSet (R M : ℕ) : Set (Key R M) :=
  Set.range inputKey ∪ Set.range constKey ∪
  {i | ∃ t < 2^R, ∃ a : Fin 5, a.val < 3 ∧ nodeKey 0 t a 0=i} ∪
  {i | ∃ j ≤ R, nodeKey R 0 3 j=i}

def summarySet (R M H : ℕ) : Set (Key R M) :=
  baseSet R M ∪ {i | ∃ h ≤ H, ∃ t < 2^(R-h), ∃ a : Fin 5, a.val < 3 ∧ ∃ j ≤ h, nodeKey h t a j=i}

def downSet (R M H : ℕ) : Set (Key R M) :=
  summarySet R M R ∪
  {i | ∃ h, H ≤ h ∧ h ≤ R ∧ ∃ t < 2^(R-h), ∃ j ≤ h, nodeKey h t 3 j=i} ∪
  {i | ∃ h, H < h ∧ h ≤ R ∧ ∃ t < 2^(R-h), ∃ j ≤ h, nodeKey h t 4 j=i}

theorem in_summary {R M H h t j : ℕ} {a : Fin 5} (hh : h ≤ H) (ht : t < 2^(R-h))
    (ha : a.val < 3) (hj : j ≤ h) : nodeKey h t a j∈summarySet R M H :=
  Or.inr ⟨h,hh,t,ht,a,ha,j,hj,rfl⟩
theorem in_const {R M H : ℕ} (b : Bool) : constKey b∈summarySet R M H :=
  Or.inl (Or.inl (Or.inl (Or.inr ⟨b,rfl⟩)))
theorem summary_zero (R M : ℕ) : summarySet R M 0 ⊆ baseSet R M := by
  intro i hi
  rcases hi with h|⟨h,hh,t,ht,a,ha,j,hj,rfl⟩
  · exact h
  · have he : h=0 := by omega
    subst h
    have he : j=0 := by omega
    subst j
    exact Or.inl (Or.inr ⟨t,by simpa using ht,a,ha,rfl⟩)
theorem down_root (R M : ℕ) : downSet R M R ⊆ summarySet R M R := by
  intro i hi
  rcases hi with (hi|⟨h,h1,h2,t,ht,j,hj,rfl⟩)|⟨h,h1,h2,t,ht,j,hj,rfl⟩
  · exact hi
  · have he : h=R := by omega
    subst h
    have ht0 : t=0 := by simpa using ht
    subst t
    exact Or.inl (Or.inr ⟨j,hj,rfl⟩)
  · omega

theorem base_model (R M n : ℕ) : Realizes (model (R:=R) (M:=M) n) (baseSet R M) 2 := by
  classical
  let leafRead (t : ℕ) : Fin (R+M+2) :=
    if t=0 then Fin.natAdd (R+M) 1
    else if ht : t-1 < M then Fin.castAdd 2 (Fin.natAdd R ⟨t-1,ht⟩)
    else Fin.natAdd (R+M) 0
  let budgetRead (j : ℕ) : Fin (R+M+2) :=
    if hj : j < R then Fin.castAdd 2 (Fin.castAdd M (⟨j,hj⟩ : Fin R).rev)
    else Fin.natAdd (R+M) 0
  let read : Key R M → Fin (R+M+2) := fun i =>
    match i with
    | .inl a => Fin.castAdd 2 a
    | .inr (.inl b) => Fin.natAdd (R+M) (if b then 1 else 0)
    | .inr (.inr (h,t,a,j)) => if h.val=0 ∧ a.val < 3 then leafRead t.val else budgetRead j.val
  apply realize_init_input _ _ read
  intro x i hi
  rcases hi with ((⟨i,rfl⟩|⟨b,rfl⟩)|⟨t,ht,a,ha,rfl⟩)|⟨j,hj,rfl⟩
  · simp [read,inputKey,model]
  · cases b <;> simp [read,constKey,model]
  · rw [model_node n x 0 t a 0 (by omega) ht (by omega)]
    have hstats := base_stats (leaves (rawS x)) t (leaves_sorted _)
    have he : valAt (leaves (rawS x)) (rawK x) n 0 t a = (if t∈leaves (rawS x) then 1 else 0) := by
      fin_cases a
      · exact hstats.1
      · exact hstats.2.1
      · exact hstats.2.2
      · simp at ha
      · simp at ha
    rw [he]
    simp only [read,nodeKey,Nat.zero_mod,Nat.mod_eq_of_lt ht,ha,true_and,if_true]
    by_cases ht0 : t=0
    · subst t
      simp [leafRead,leaf_mem,natBit]
    · by_cases htM : t-1 < M
      · have hleaf : t∈leaves (rawS x) ↔ rawS x ⟨t-1,htM⟩=true := by
          rw [leaf_mem]
          constructor
          · rintro (h|⟨i,hi,hs⟩)
            · contradiction
            · have hh : i=⟨t-1,htM⟩ := Fin.ext (by change i.val=t-1; omega)
              simpa [hh] using hs
          · intro hs
            exact Or.inr ⟨⟨t-1,htM⟩,by change t=t-1+1; omega,hs⟩
        simp only [leafRead,ht0,if_false,htM,dif_pos,pair_left,hleaf,natBit,pow_zero,Nat.div_one]
        change x (Fin.natAdd R ⟨t-1,htM⟩) = decide ((if rawS x ⟨t-1,htM⟩=true then 1 else 0)%2=1)
        unfold rawS
        cases x (Fin.natAdd R ⟨t-1,htM⟩) <;> rfl
      · have hleaf : t∉leaves (rawS x) := by
          rw [leaf_mem]
          rintro (h|⟨i,hi,_⟩)
          · contradiction
          · have := i.isLt; omega
        simp [leafRead,ht0,htM,hleaf,natBit]
  · have ht : 0 < 2^R := Nat.two_pow_pos _
    rw [model_node n x R 0 3 j (by omega) ht hj]
    have hb : budgetAt (leaves (rawS x)) (rawK x) R 0=rawK x := by
      simp [budgetAt,before,Nat.min_eq_left (rawK_bound x).le]
    change pairBits x _ (read (nodeKey R 0 3 j))=natBit (budgetAt _ _ R 0) j
    rw [hb]
    simp only [read,nodeKey,Nat.mod_eq_of_lt (show R < R+1 by omega),Nat.zero_mod,
      Nat.mod_eq_of_lt (show j < R+1 by omega)]
    have hf : ¬(R=0 ∧ (3:Fin 5).val < 3) := by simp
    rw [if_neg hf]
    by_cases h : j < R
    · have hk : (fun i : Fin R => x (Fin.castAdd M i.rev)) = fun i => natBit (rawK x) i.val := by
        apply decodeLE_injective R
        rw [decode_natBit _ _ (rawK_bound x)]
        rfl
      simp [budgetRead,h]
      exact congrFun hk ⟨j,h⟩
    · have he : j=R := by omega
      subst j
      simp [budgetRead,natBit_zero _ _ (rawK_bound x)]

end
end GapTreeProof

/-! GapUp -/
open WitnessIsolation.AffineCollapse ParityCircuitProof
namespace GapTreeProof
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def sumField (a : Fin 6) : Fin 5 := ⟨a.val%3,by have := Nat.mod_lt a.val (by decide : 0 < 3); omega⟩
def sumChild (t : ℕ) (a : Fin 6) : ℕ := if a.val < 3 then 2*t else 2*t+1
def sumRead {R M : ℕ} (h t : ℕ) (i : Fin (6*(h+1))) : Key R M :=
  let (a,j) := finProdFinEquiv.symm i
  nodeKey h (sumChild t a) (sumField a) j.val
def sumWrite {R M : ℕ} (h t : ℕ) (i : Fin (3*(h+2))) : Key R M :=
  let (a,j) := finProdFinEquiv.symm i
  nodeKey (h+1) t (Fin.castLE (by decide : 3 ≤ 5) a) j.val

theorem sumField_lt (a : Fin 6) : (sumField a).val < 3 := Nat.mod_lt _ (by decide)

theorem sumRead_ok {R M h t : ℕ} (hh : h < R) (ht : t < 2^(R-(h+1))) (i : Fin (6*(h+1))) :
    sumRead (R:=R) (M:=M) h t i ∈ summarySet R M h := by
  unfold sumRead
  obtain ⟨a,j⟩ := finProdFinEquiv.symm i
  have hc := child_lt R h t hh ht
  apply in_summary (by omega) _ (sumField_lt a) (by omega)
  unfold sumChild
  split <;> omega

theorem sumRead_values {R M : ℕ} (h t n : ℕ) (hh : h < R) (ht : t < 2^(R-(h+1)))
    (x : Bits (R+M)) (a : Fin 6) :
    decodeLE (fieldBits (model n x ∘ sumRead h t) a)=
      valAt (leaves (rawS x)) (rawK x) n h (sumChild t a) (sumField a) := by
  have hc := child_lt R h t hh ht
  have hchild : sumChild t a < 2^R := by
    have hpow := pow_le_root R h
    unfold sumChild
    split <;> omega
  have hb := field_bound (leaves (rawS x)) (rawK x) n h (sumChild t a) (leaves_sorted _) (sumField a) (sumField_lt a)
  have hb' : valAt (leaves (rawS x)) (rawK x) n h (sumChild t a) (sumField a) < 2^(h+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos h
    omega
  have he : fieldBits (model n x ∘ sumRead h t) a =
      fun j => natBit (valAt (leaves (rawS x)) (rawK x) n h (sumChild t a) (sumField a)) j.val := by
    funext j
    simp only [fieldBits,Function.comp_def,sumRead,Equiv.symm_apply_apply]
    exact model_node n x h _ _ _ (by omega) hchild (by omega)
  rw [he,decode_natBit _ _ hb']

def levelCost (h : ℕ) := 100000000*(h+3)^4

theorem summary_cost_bound (h : ℕ) : 2000*(h+3)*(3*(h+2)) ≤ levelCost h := by
  unfold levelCost
  ring_nf
  omega

theorem sumNodeCircuit {R M : ℕ} (h t n : ℕ) (hh : h < R) (ht : t < 2^(R-(h+1))) :
    ∃ c : Circuit (6*(h+1)) (3*(h+2)), c.size ≤ levelCost h ∧
      ∀ x : Bits (R+M), ∀ j, c.eval (model n x ∘ sumRead h t) j =
        model n x (sumWrite h t j) := by
  obtain ⟨c,hc,he⟩ := summaryCircuit h
  refine ⟨c,hc.trans (summary_cost_bound h),?_⟩
  intro x j
  let xs := leaves (rawS x)
  let k := rawK x
  let input := model n x ∘ sumRead h t
  have hs : xs.Pairwise (·<·) := leaves_sorted _
  have hv (a : Fin 6) : decodeLE (fieldBits input a)=valAt xs k n h (sumChild t a) (sumField a) :=
    sumRead_values h t n hh ht x a
  have hb (a : Fin 6) : decodeLE (fieldBits input a) ≤ 2^h := by
    rw [hv a]
    exact field_bound xs k n h _ hs _ (sumField_lt a)
  have hform := summaryForms_values h input hb
  simp only [hv] at hform
  have hp : ∀ a : Fin 3, value (summaryForms h a) input=valAt xs k n (h+1) t (Fin.castLE (by decide : 3 ≤ 5) a) := by
    intro a
    fin_cases a
    · change value (summaryForms h 0) input=countAt xs (h+1) t
      rw [count_combine xs h t hs]
      exact hform.1
    · change value (summaryForms h 1) input=firstAt xs (h+1) t
      rw [first_combine xs h t hs]
      exact hform.2.1
    · change value (summaryForms h 2) input=lastAt xs (h+1) t
      rw [last_combine xs h t hs]
      exact hform.2.2
  have hbits (a : Fin 3) : fieldBits (c.eval input) a =
      fun j : Fin (h+2) => natBit (valAt xs k n (h+1) t (Fin.castLE (by decide : 3 ≤ 5) a)) j.val := by
    apply field_value_of_decode
    · have hh' := field_bound xs k n (h+1) t hs (Fin.castLE (by decide : 3 ≤ 5) a) (by exact a.isLt)
      rw [pow_succ]
      have := Nat.two_pow_pos (h+1)
      omega
    · rw [he]
      exact hp a
  let a := (finProdFinEquiv.symm j).1
  let b := (finProdFinEquiv.symm j).2
  have hje : finProdFinEquiv (a,b)=j := finProdFinEquiv.apply_symm_apply j
  rw [←hje]
  change fieldBits (c.eval input) a b=_
  rw [hbits]
  simp only [sumWrite,Equiv.symm_apply_apply]
  symm
  exact model_node n x (h+1) t _ _ (by omega) (ht.trans_le (pow_le_root R (h+1))) (by omega)

def upCost (R : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => upCost R h+2^(R-(h+1))*levelCost h

theorem summary_all (R M n H : ℕ) (hH : H ≤ R) :
    Realizes (model (R:=R) (M:=M) n) (summarySet R M H) (2+upCost R H) := by
  induction H with
  | zero => exact realize_mono _ (base_model R M n) (summary_zero R M) (by simp [upCost])
  | succ h ih =>
    have hh : h < R := by omega
    have old := ih (by omega)
    have upd := realize_many (model (R:=R) (M:=M) n) (summarySet R M h) _ old
      (fun t : Fin (2^(R-(h+1))) => sumRead h t.val)
      (fun t : Fin (2^(R-(h+1))) => sumWrite h t.val)
      (fun t j => sumRead_ok hh t.isLt j)
      (fun t => sumNodeCircuit h t.val n hh t.isLt)
    apply realize_mono _ upd
    · intro i hi
      rcases hi with hi|⟨h',hh',t,ht,a,ha,j,hj,rfl⟩
      · exact Or.inl (Or.inl hi)
      · by_cases he : h' ≤ h
        · exact Or.inl (in_summary he ht ha hj)
        · have heq : h'=h+1 := by omega
          subst h'
          refine Or.inr ⟨⟨t,ht⟩,finProdFinEquiv (⟨a.val,ha⟩,⟨j,by omega⟩),?_⟩
          simp only [sumWrite,Equiv.symm_apply_apply]
          rfl
    · simp [upCost,Nat.add_assoc]

end
end GapTreeProof

/-! GapDown -/
open WitnessIsolation.AffineCollapse ParityCircuitProof
namespace GapTreeProof
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def downField (a : Fin 5) : Fin 5 := ![3,0,0,2,1] a
def downHeight (h : ℕ) (a : Fin 5) : ℕ := if a=0 then h+1 else h
def downChild (t : ℕ) (a : Fin 5) : ℕ := if a=0 then t else if a=1 ∨ a=3 then 2*t else 2*t+1
def downRead {R M : ℕ} (h t : ℕ) (i : Fin (5*(h+2))) : Key R M :=
  let (a,j) := finProdFinEquiv.symm i
  if j.val ≤ downHeight h a then nodeKey (downHeight h a) (downChild t a) (downField a) j.val
  else constKey false

def outHeight (h : ℕ) (a : Fin 3) : ℕ := if a=2 then h+1 else h
def outChild (t : ℕ) (a : Fin 3) : ℕ := if a=2 then t else if a=0 then 2*t else 2*t+1
def outField (a : Fin 3) : Fin 5 := if a=2 then 4 else 3
def downWrite {R M : ℕ} (h t : ℕ) (i : Fin (3*(h+2))) : Key R M :=
  let (a,j) := finProdFinEquiv.symm i
  nodeKey (outHeight h a) (outChild t a) (outField a) j.val

theorem down_child_bound (R h t : ℕ) (hh : h < R) (ht : t < 2^(R-(h+1))) (a : Fin 5) :
    downChild t a < 2^(R-downHeight h a) := by
  have hc := child_lt R h t hh ht
  fin_cases a <;> simpa [downChild,downHeight] using (by first | exact ht | exact hc.1 | exact hc.2)

theorem downField_lt (a : Fin 5) (ha : a≠0) : (downField a).val < 3 := by
  fin_cases a <;> simp_all [downField]

theorem downRead_ok {R M h t : ℕ} (hh : h < R) (ht : t < 2^(R-(h+1))) (i : Fin (5*(h+2))) :
    downRead (R:=R) (M:=M) h t i∈downSet R M (h+1) := by
  let a := (finProdFinEquiv.symm i).1
  let j := (finProdFinEquiv.symm i).2
  change (if j.val ≤ downHeight h a then nodeKey (downHeight h a) (downChild t a) (downField a) j.val else constKey false)∈downSet R M (h+1)
  by_cases hj : j.val ≤ downHeight h a
  · rw [if_pos hj]
    by_cases ha : a=0
    · rw [ha] at hj ⊢
      change nodeKey (h+1) t 3 j.val∈downSet R M (h+1)
      exact Or.inl (Or.inr ⟨h+1,by omega,by omega,t,ht,j.val,by omega,rfl⟩)
    · have hh' : downHeight h a=h := by simp [downHeight,ha]
      have ha' : (downField a).val < 3 := downField_lt a ha
      have hc := down_child_bound R h t hh ht a
      rw [hh'] at hc hj ⊢
      exact Or.inl (Or.inl (in_summary (by omega : h ≤ R) hc ha' hj))
  · rw [if_neg hj]
    exact Or.inl (Or.inl (in_const false))

theorem down_val_bound (xs : List Nat) (k n h t : ℕ) (hs : xs.Pairwise (·<·)) (a : Fin 5) :
    valAt xs k n (downHeight h a) (downChild t a) (downField a) ≤ 2^(downHeight h a) := by
  fin_cases a
  · exact Nat.min_le_right _ _
  · exact count_bound xs h (2*t) hs
  · exact count_bound xs h (2*t+1) hs
  · exact last_bound xs h (2*t)
  · exact first_bound xs h (2*t+1)

theorem downRead_values {R M : ℕ} (h t n : ℕ) (hh : h < R) (ht : t < 2^(R-(h+1)))
    (x : Bits (R+M)) (a : Fin 5) :
    decodeLE (fieldBits (model n x ∘ downRead h t) a)=
      valAt (leaves (rawS x)) (rawK x) n (downHeight h a) (downChild t a) (downField a) := by
  let v := valAt (leaves (rawS x)) (rawK x) n (downHeight h a) (downChild t a) (downField a)
  have hv : v ≤ 2^(downHeight h a) := down_val_bound _ _ _ _ _ (leaves_sorted _) a
  have hh' : downHeight h a ≤ h+1 := by unfold downHeight; split <;> omega
  have hv' : v < 2^(h+2) := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hh'
    rw [pow_succ]
    have := Nat.two_pow_pos (h+1)
    omega
  have ht' := (down_child_bound R h t hh ht a).trans_le (pow_le_root R (downHeight h a))
  change decodeLE (fieldBits (model n x ∘ downRead h t) a)=v
  have he : fieldBits (model n x ∘ downRead h t) a=fun j => natBit v j.val := by
    funext j
    simp only [fieldBits,Function.comp_def,downRead,Equiv.symm_apply_apply]
    split
    · exact model_node n x _ _ _ _ (by omega) ht' (by omega)
    · rename_i hj
      rw [model_const]
      symm
      apply natBit_zero
      have hp : 2^(downHeight h a+1) ≤ 2^j.val := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ] at hp
      have := Nat.two_pow_pos (downHeight h a)
      omega
  rw [he,decode_natBit _ _ hv']

theorem down_cost_bound (h : ℕ) : 10000000*(h+3)^3*(3*(h+2)) ≤ levelCost h := by
  unfold levelCost
  ring_nf
  omega

theorem downNodeCircuit {R M : ℕ} (h t n : ℕ) (hh : h < R) (ht : t < 2^(R-(h+1))) :
    ∃ c : Circuit (5*(h+2)) (3*(h+2)), c.size ≤ levelCost h ∧
      ∀ x : Bits (R+M), ∀ j, c.eval (model n x ∘ downRead h t) j =
        model n x (downWrite h t j) := by
  obtain ⟨c,hc,he⟩ := downCircuit h n
  refine ⟨c,hc.trans (down_cost_bound h),?_⟩
  intro x j
  let xs := leaves (rawS x)
  let k := rawK x
  let input := model n x ∘ downRead h t
  have hs : xs.Pairwise (·<·) := leaves_sorted _
  have hv (a : Fin 5) : decodeLE (fieldBits input a)=valAt xs k n (downHeight h a) (downChild t a) (downField a) :=
    downRead_values h t n hh ht x a
  have hb (a : Fin 5) (ha : a≠0) : decodeLE (fieldBits input a) ≤ 2^h := by
    rw [hv a]
    have h := down_val_bound xs k n h t hs a
    simpa [downHeight,ha] using h
  have hform := downForms_values h n input hb
  simp only [hv] at hform
  have hp : ∀ a : Fin 3, value (downForms h n a) input=
      valAt xs k n (outHeight h a) (outChild t a) (outField a) := by
    intro a
    fin_cases a
    · change value (downForms h n 0) input=budgetAt xs k h (2*t)
      rw [budget_left xs k h t]
      exact hform.1
    · change value (downForms h n 1) input=budgetAt xs k h (2*t+1)
      rw [budget_right xs k h t hs]
      exact hform.2.1
    · change value (downForms h n 2) input=gapAt xs k n (h+1) t
      rw [gap_combine xs k n h t hs]
      exact hform.2.2
  have hbits (a : Fin 3) : fieldBits (c.eval input) a =
      fun j : Fin (h+2) => natBit (valAt xs k n (outHeight h a) (outChild t a) (outField a)) j.val := by
    apply field_value_of_decode
    · fin_cases a
      · change budgetAt xs k h (2*t) < 2^(h+2)
        have hb := Nat.min_le_right (k-(before xs ((2*t)*2^h)).length) (2^h)
        change budgetAt xs k h (2*t) ≤ 2^h at hb
        rw [pow_add]; have := Nat.two_pow_pos h; omega
      · change budgetAt xs k h (2*t+1) < 2^(h+2)
        have hb := Nat.min_le_right (k-(before xs ((2*t+1)*2^h)).length) (2^h)
        change budgetAt xs k h (2*t+1) ≤ 2^h at hb
        rw [pow_add]; have := Nat.two_pow_pos h; omega
      · change gapAt xs k n (h+1) t < 2^(h+2)
        exact (gap_bound xs k n h t hs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [he]
      exact hp a
  let a := (finProdFinEquiv.symm j).1
  let b := (finProdFinEquiv.symm j).2
  have hje : finProdFinEquiv (a,b)=j := finProdFinEquiv.apply_symm_apply j
  rw [←hje]
  change fieldBits (c.eval input) a b=_
  rw [hbits]
  simp only [downWrite,Equiv.symm_apply_apply]
  have hout : outHeight h a ≤ R := by unfold outHeight; split <;> omega
  have ht' : outChild t a < 2^R := by
    have hc := child_lt R h t hh ht
    have hpow := pow_le_root R h
    have hpow' := pow_le_root R (h+1)
    unfold outChild
    split
    · omega
    · split <;> omega
  symm
  exact model_node n x _ _ _ _ hout ht' (by omega)

theorem down_step (R M n h B : ℕ) (hh : h < R)
    (old : Realizes (model (R:=R) (M:=M) n) (downSet R M (h+1)) B) :
    Realizes (model (R:=R) (M:=M) n) (downSet R M h)
      (B+2^(R-(h+1))*levelCost h) := by
  have upd := realize_many (model (R:=R) (M:=M) n) (downSet R M (h+1)) _ old
    (fun t : Fin (2^(R-(h+1))) => downRead h t.val)
    (fun t : Fin (2^(R-(h+1))) => downWrite h t.val)
    (fun t j => downRead_ok hh t.isLt j)
    (fun t => downNodeCircuit h t.val n hh t.isLt)
  apply realize_mono _ upd
  · intro i hi
    rcases hi with (hi|⟨h',hlo,hhi,t,ht,j,hj,rfl⟩)|⟨h',hlo,hhi,t,ht,j,hj,rfl⟩
    · exact Or.inl (Or.inl (Or.inl hi))
    · by_cases he : h+1 ≤ h'
      · exact Or.inl (Or.inl (Or.inr ⟨h',he,hhi,t,ht,j,hj,rfl⟩))
      · have heq : h'=h := by omega
        subst h'
        have ht' : t/2 < 2^(R-(h+1)) := by
          rw [child_count R h hh] at ht
          omega
        by_cases ht0 : t%2=0
        · refine Or.inr ⟨⟨t/2,ht'⟩,finProdFinEquiv ((0:Fin 3),⟨j,by omega⟩),?_⟩
          simp only [downWrite,Equiv.symm_apply_apply]
          change nodeKey h (2*(t/2)) 3 j=nodeKey h t 3 j
          rw [show 2*(t/2)=t by omega]
        · refine Or.inr ⟨⟨t/2,ht'⟩,finProdFinEquiv ((1:Fin 3),⟨j,by omega⟩),?_⟩
          simp only [downWrite,Equiv.symm_apply_apply]
          change nodeKey h (2*(t/2)+1) 3 j=nodeKey h t 3 j
          rw [show 2*(t/2)+1=t by omega]
    · by_cases he : h+1 < h'
      · exact Or.inl (Or.inr ⟨h',he,hhi,t,ht,j,hj,rfl⟩)
      · have heq : h'=h+1 := by omega
        subst h'
        refine Or.inr ⟨⟨t,ht⟩,finProdFinEquiv ((2:Fin 3),⟨j,by omega⟩),?_⟩
        simp only [downWrite,Equiv.symm_apply_apply]
        rfl
  · exact Nat.le_refl _

theorem down_all (R M n H : ℕ) (hH : H ≤ R) (B : ℕ)
    (old : Realizes (model (R:=R) (M:=M) n) (downSet R M H) B) :
    Realizes (model (R:=R) (M:=M) n) (downSet R M 0) (B+upCost R H) := by
  induction H generalizing B with
  | zero => simpa [upCost] using old
  | succ h ih =>
    have hstep := down_step R M n h B (by omega) old
    have h := ih (by omega) _ hstep
    simpa [upCost,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

end
end GapTreeProof

/-! GapOutput -/
open WitnessIsolation.AffineCollapse ParityCircuitProof
namespace GapTreeProof
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def potential (h : ℕ) := 100000000*(h+20)^4
theorem potential_step (h : ℕ) : levelCost h+potential (h+1) ≤ 2*potential h := by
  unfold levelCost potential
  ring_nf
  omega
theorem upCost_potential (R H : ℕ) (hh : H ≤ R) :
    upCost R H + 2^(R-H)*potential H  ≤  2^R*potential 0 := by
  induction H with
  | zero => simp [upCost]
  | succ h ih =>
    have hR : h < R := by omega
    have hi := ih (by omega)
    have hstep := Nat.mul_le_mul_left (2^(R-(h+1))) (potential_step h)
    rw [Nat.mul_add] at hstep
    have he : 2^(R-(h+1))*(2*potential h)=2^(R-h)*potential h := by
      rw [child_count R h hR]
      ring
    rw [he] at hstep
    simp only [upCost]
    omega

theorem upCost_linear (R H : ℕ) (hh : H ≤ R) : upCost R H ≤ 2^R*potential 0 :=
  (Nat.le_add_right _ _).trans (upCost_potential R H hh)

abbrev Label := ℕ × ℕ × ℕ
def levelLabels (R h : ℕ) : List Label :=
  (List.range (2^(R-h))).flatMap fun t => List.ofFn (fun j : Fin h => (h,t,h-1-j.val))
def labelsThrough (R : ℕ) : ℕ → List Label
  | 0 => []
  | h+1 => labelsThrough R h ++ levelLabels R (h+1)

theorem levelLabels_length (R h : ℕ) : (levelLabels R h).length=2^(R-h)*h := by
  unfold levelLabels
  have he (l : List ℕ) : (l.flatMap fun t => List.ofFn (fun j : Fin h => (h,t,h-1-j.val))).length=l.length*h := by
    induction l with
    | nil => simp
    | cons a as ih => simp [ih,Nat.add_mul,Nat.add_comm]
  rw [he,List.length_range]

theorem levelLabels_mem (R h : ℕ) (a : Label) (ha : a∈levelLabels R h) :
    a.1=h ∧ a.2.1 < 2^(R-h) ∧ a.2.2 < h := by
  unfold levelLabels at ha
  obtain ⟨t,ht,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
  exact ⟨rfl,List.mem_range.mp ht,by change h-1-j.val < h; have := j.isLt; omega⟩

theorem labels_mem (R H : ℕ) (a : Label) (ha : a∈labelsThrough R H) :
    0 < a.1 ∧ a.1 ≤ H ∧ a.2.1 < 2^(R-a.1) ∧ a.2.2 < a.1 := by
  induction H with
  | zero => simp [labelsThrough] at ha
  | succ h ih =>
    simp only [labelsThrough,List.mem_append] at ha
    rcases ha with hmem|hmem
    · obtain ⟨hp,hH,ht,hb⟩ := ih hmem
      exact ⟨hp,by omega,ht,hb⟩
    · obtain ⟨he,ht,hb⟩ := levelLabels_mem R (h+1) a hmem
      exact ⟨by omega,by omega,by simpa only [he],by omega⟩

theorem labels_length (R H : ℕ) (hh : H ≤ R) :
    (labelsThrough R H).length ≤ upCost R H := by
  induction H with
  | zero => simp [labelsThrough,upCost]
  | succ h ih =>
    simp only [labelsThrough,List.length_append,levelLabels_length,upCost]
    have hi := ih (by omega)
    have hcost : h+1 ≤ levelCost h := by unfold levelCost; ring_nf; omega
    have hm := Nat.mul_le_mul_left (2^(R-(h+1))) hcost
    omega

def labelKey {R M : ℕ} (a : Label) : Key R M := nodeKey a.1 a.2.1 4 a.2.2

theorem modelCircuit (R M n : ℕ) :
    ∃ c : Circuit (R+M) (labelsThrough R R).length,
      c.size ≤ 2+2*upCost R R ∧
      ∀ x (i : Fin (labelsThrough R R).length),
        let a := (labelsThrough R R)[i.val]'i.isLt
        c.eval x i=natBit (gapAt (leaves (rawS x)) (rawK x) n a.1 a.2.1) a.2.2 := by
  have hsummary := summary_all R M n R (by omega)
  have hroot := realize_mono _ hsummary (down_root R M) (Nat.le_refl _)
  have hall := down_all R M n R (by omega) _ hroot
  obtain ⟨c,hc,he⟩ := hall
  let read : Fin (labelsThrough R R).length → Fin (Fintype.card (Key R M)) :=
    fun i => Fintype.equivFin _ (labelKey ((labelsThrough R R)[i.val]'i.isLt))
  refine ⟨compose c (wireCircuit read),?_,?_⟩
  · simp [compose_size]
    omega
  · intro x i
    let a := (labelsThrough R R)[i.val]'i.isLt
    have hm := labels_mem R R a (List.getElem_mem i.isLt)
    have hav : labelKey (R:=R) (M:=M) a ∈ downSet R M 0 := by
      exact Or.inr ⟨a.1,hm.1,hm.2.1,a.2.1,hm.2.2.1,a.2.2,by omega,rfl⟩
    simp only [compose_eval,wire_eval,Function.comp_def]
    change dec (c.eval x) (labelKey a)=_
    rw [he x _ hav]
    exact model_node n x _ _ _ _ hm.2.1 (hm.2.2.1.trans_le (pow_le_root R a.1)) (by omega)

end
end GapTreeProof

/-! GapBridge -/
open WitnessIsolation.AffineCollapse ParityCircuitProof
open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels
namespace GapTreeProof
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem official_bits (w v : ℕ) (hv : v < 2^w) :
    natToBits w v = fun j => natBit v (w-1-j.val) := by
  have hnat : bitsToNat (natToBits w v)=v := by
    rw [←bitsEquivFin_apply]
    simp [natToBits,Nat.mod_eq_of_lt hv]
  have he : decodeLE (natToBits w v ∘ Fin.rev)=v := by
    rw [decodeLE_rev]
    exact hnat
  have he' : natToBits w v ∘ Fin.rev = fun j : Fin w => natBit v j.val := by
    apply decodeLE_injective w
    rw [he,decode_natBit _ _ hv]
  funext j
  have h := congrFun he' j.rev
  simpa [Function.comp_def,Fin.val_rev,show w-(j.val+1)=w-1-j.val by omega] using h

theorem official_node {M : ℕ} (s : Qubits M) (h t k n : ℕ) (hh : 0 < h) :
    nodeGap s k n h t=gapAt (leaves s) k n h t := by
  have he : nodeGap s k n h t =
      (match (gapList (leaves s) k).find? (originalPred h t n) with
      | none => 0 | some z => z.2-z.1) := by
    unfold nodeGap
    change (match (gapList (leaves s) k).find? (originalPred h t n) with
      | none => 0 | some (a,b) => b-a) = _
    cases (gapList (leaves s) k).find? (originalPred h t n) with
    | none => rfl
    | some p => cases p; rfl
  rw [he]
  exact node_semantics s h t k n hh

theorem rawS_append (R M : ℕ) (x : Bits R) (s : Bits M) :
    rawS (Fin.append x s)=s := by
  funext i
  simp [rawS]

theorem rawK_append (R M k : ℕ) (s : Bits M) (hk : k < 2^R) :
    rawK (Fin.append (natToBits R k) s)=k := by
  unfold rawK
  have he : (fun i : Fin R => Fin.append (natToBits R k) s (Fin.castAdd M i.rev)) =
      natToBits R k ∘ Fin.rev := by funext i; simp [Function.comp_def]
  rw [he,decodeLE_rev]
  change bitsToNat (natToBits R k)=k
  rw [←bitsEquivFin_apply]
  simp [natToBits,Nat.mod_eq_of_lt hk]

def fieldList (R H : ℕ) (field : ℕ → ℕ → ℕ) : List Bool :=
  (List.range (H+1)).flatMap fun h => (List.range (2^(R-h))).flatMap fun t =>
    List.ofFn (natToBits h (field h t))

theorem label_map_level (R h : ℕ) (field : ℕ → ℕ → ℕ)
    (hf : ∀ t < 2^(R-h), field h t < 2^h) :
    (levelLabels R h).map (fun a => natBit (field a.1 a.2.1) a.2.2) =
      (List.range (2^(R-h))).flatMap fun t => List.ofFn (natToBits h (field h t)) := by
  unfold levelLabels
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro t ht
  rw [List.map_ofFn,official_bits h (field h t) (hf t (List.mem_range.mp ht))]
  rfl

theorem label_map_fields (R H : ℕ) (field : ℕ → ℕ → ℕ)
    (hf : ∀ h, 0 < h → h ≤ H → ∀ t < 2^(R-h), field h t < 2^h) :
    (labelsThrough R H).map (fun a => natBit (field a.1 a.2.1) a.2.2) =
      fieldList R H field := by
  induction H with
  | zero =>
    simp only [labelsThrough,List.map_nil,fieldList,List.range_succ,List.range_zero,List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.ofFn_zero]
    simp
  | succ h ih =>
    rw [labelsThrough,List.map_append,ih (fun j hj hle t ht => hf j hj (by omega) t ht),
      label_map_level R (h+1) field (hf _ (by omega) (by omega))]
    unfold fieldList
    conv_rhs => rw [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem labels_treeWidth (M : ℕ) :
    (labelsThrough (Nat.clog 2 (M+1)) (Nat.clog 2 (M+1))).length=treeWidth M := by
  let R := Nat.clog 2 (M+1)
  have he := label_map_fields R R (fun _ _ => 0) (by intro h hh hR t ht; exact Nat.two_pow_pos _)
  have h := congrArg List.length he
  simpa [fieldList,treeWidth,treeFields,R] using h

theorem tree_fields_model {M : ℕ} (s : Qubits M) (k n : ℕ) :
    (labelsThrough (Nat.clog 2 (M+1)) (Nat.clog 2 (M+1))).map
      (fun a => natBit (gapAt (leaves s) k n a.1 a.2.1) a.2.2) =
    treeFields M (nodeGap s k n) := by
  let R := Nat.clog 2 (M+1)
  change (labelsThrough R R).map _=fieldList R R (nodeGap s k n)
  rw [←label_map_fields R R (nodeGap s k n)]
  · apply List.map_congr_left
    intro a ha
    rw [official_node s _ _ _ _ (labels_mem R R a ha).1]
  · intro h hh hR t ht
    rw [official_node s _ _ _ _ hh]
    obtain ⟨h',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
    exact gap_bound _ _ _ _ _ (leaves_sorted s)

theorem padded_bound (M : ℕ) (hM : 1 ≤ M) : 2^(Nat.clog 2 (M+1)) ≤ 2*M := by
  have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < M+1 by omega)
  change 2^(Nat.clog 2 (M+1)-1) < M+1 at hp
  have hR := Nat.clog_pos (by decide : 1 < 2) (show 1 < M+1 by omega)
  have he : 2^(Nat.clog 2 (M+1))=2^(Nat.clog 2 (M+1)-1)*2 := by
    conv_lhs => rw [show Nat.clog 2 (M+1)=Nat.clog 2 (M+1)-1+1 by omega,pow_succ]
  rw [he]
  omega

theorem classical_main :
    ∀ κ : ℕ, 1 ≤ κ → ∃ C : ℕ, ∀ n M : ℕ, 1 ≤ n → 1 ≤ M → n ≤ κ*M → M ≤ κ*n →
      let d := Nat.clog 2 (M+1)
      ∃ c : Circuit (d+M) (treeWidth M),
        c.size+treeWidth M ≤ C*n ∧
        ∀ k : ℕ, k ≤ M → ∀ s : Qubits M,
          c.eval (Fin.append (natToBits d k) s)=gapTree s k n := by
  intro κ hκ
  refine ⟨2+6*potential 0*κ,?_⟩
  intro n M hn hM hnm hmn
  let R := Nat.clog 2 (M+1)
  obtain ⟨c,hc,he⟩ := modelCircuit R M n
  have hw : (labelsThrough R R).length=treeWidth M := labels_treeWidth M
  let castWire : Fin (treeWidth M) → Fin (labelsThrough R R).length := Fin.cast hw.symm
  refine ⟨compose c (wireCircuit castWire),?_,?_⟩
  · simp only [compose_size,wire_size,Nat.add_zero]
    have hwidth : treeWidth M ≤ upCost R R := by rw [←hw]; exact labels_length R R (by omega)
    have hup := upCost_linear R R (by omega)
    have hpad : 2^R ≤ 2*M := padded_bound M hM
    have hc1 : 2^R*potential 0 ≤ (2*M)*potential 0 := Nat.mul_le_mul_right _ hpad
    have hc2 : (2*M)*potential 0 ≤ (2*(κ*n))*potential 0 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmn)
    have hconst : (2*(κ*n))*potential 0*3=(6*potential 0*κ)*n := by ring
    rw [Nat.add_mul]
    omega
  · intro k hk s
    have hk' : k < 2^R := by
      have hp := Nat.le_pow_clog (by decide : 1 < 2) (M+1)
      dsimp [R]
      omega
    funext i
    simp only [compose_eval,wire_eval,Function.comp_def]
    rw [he]
    rw [rawS_append,rawK_append R M k s hk']
    unfold gapTree
    rw [←tree_fields_model s k n]
    simp only [List.getD,List.getElem?_map]
    have hi : i.val < (labelsThrough R R).length := by rw [hw]; exact i.isLt
    rw [List.getElem?_eq_getElem hi]
    rfl

end
end GapTreeProof

open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels WitnessIsolation.AffineCollapse
theorem solution :
    ∀ κ : ℕ, 1  ≤  κ → ∃ C : ℕ, ∀ n M : ℕ, 1  ≤  n → 1  ≤  M → n  ≤  κ * M → M  ≤  κ * n →
      let d := Nat.clog 2 (M + 1)
      ∃ c : ConstOverheadCompile.Main.Supplement.AppendixModels.BoolCircuit (d+M) (treeWidth M),
        c.size+treeWidth M  ≤  C*n ∧
        ∀ k : ℕ, k  ≤  M → ∀ s : Qubits M,
          c.eval (Fin.append (natToBits d k) s)=gapTree s k n := GapTreeProof.classical_main
