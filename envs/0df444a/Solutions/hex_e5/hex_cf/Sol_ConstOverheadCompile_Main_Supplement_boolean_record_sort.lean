-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.boolean_record_sort
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T18:08:56.822927+00:00
-- url     : https://prove2.me/submissions/bd6e985a-14de-4166-8d5e-039cedcd81fc

import Mathlib
import Theorems.hex_d5.hex_ec.Thm_AKSSorting_Core_aks_sorting_network_log_depth
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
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
    ∃ d : Circuit n m, d.size ≤ c.size+((List.ofFn fs).map Formula.cost).sum ∧
      ∀ x : Bits n, ∀ j : Fin m, d.eval x j = (fs j).eval (c.eval x) := by
  obtain ⟨d,outs,hlen,hout,hs,_,heval⟩ :=
    extend_formulas (blank c) c.outputs c.outputs_valid (List.ofFn fs)
  have hlen' : outs.length = m := by simpa using hlen
  let out (j : Fin m) : Nat := outs[j.val]'(by omega)
  let d' : Circuit n m := ⟨d.gates,d.valid,out,fun j => hout _ (List.getElem_mem ..)⟩
  refine ⟨d',?_,?_⟩
  · change d.gates.length ≤ c.gates.length+_
    simpa [blank] using Nat.le_of_eq hs
  · intro x j
    have h := congrArg (fun l : List Bool => l.getD j.val false) (heval x)
    have hj : j.val < outs.length := by omega
    simp [List.getD,hj,j.isLt] at h
    exact h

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

def Formula.all {n : ℕ} : List (Formula n) → Formula n
  | [] => .lit true
  | a::as => .and a (all as)

theorem all_eval {n : ℕ} (x : Bits n) (fs : List (Formula n)) :
    (Formula.all fs).eval x = true ↔ ∀ f ∈ fs, f.eval x = true := by
  induction fs with
  | nil => simp [Formula.all,Formula.eval]
  | cons a as ih => simp [Formula.all,Formula.eval,ih]

theorem all_cost {n : ℕ} (fs : List (Formula n)) (k : ℕ)
    (hk : ∀ f ∈ fs, f.cost ≤ k) :
    (Formula.all fs).cost ≤ 1+(k+1)*fs.length := by
  induction fs with
  | nil => simp [Formula.all,Formula.cost]
  | cons f fs ih =>
    have hf := hk f (by simp)
    have hi := ih (fun g hg => hk g (by simp [hg]))
    simp only [Formula.all,Formula.cost,List.length_cons]
    rw [Nat.mul_succ]
    omega

variable {r : ℕ}
abbrev Port (r : ℕ) := Fin (6*r) × Fin 13

def edgeNeighbors (nbr : Fin (6*r) → Fin 13 → Fin r) (e : Port r) :=
  ((Finset.univ : Finset (Port r)).filter
    (fun f => nbr f.1 f.2 = nbr e.1 e.2 ∧ f ≠ e)).toList

def eligible (nbr : Fin (6*r) → Fin 13 → Fin r) (e : Port r) : Formula (6*r) :=
  .and (.var e.1) (Formula.all ((edgeNeighbors nbr e).map (fun f => Formula.neg (.var f.1))))

def earlierPorts (p : Fin 13) : List (Fin 13) :=
  ((Finset.univ : Finset (Fin 13)).filter (fun j => j < p)).toList

def pick (nbr : Fin (6*r) → Fin 13 → Fin r) (e : Port r) : Formula (6*r) :=
  .and (eligible nbr e)
    (Formula.all ((earlierPorts e.2).map (fun j => Formula.neg (eligible nbr (e.1,j)))))

def IsEligible (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Bits (6*r)) (e : Port r) : Prop :=
  x e.1 = true ∧ ∀ f : Port r, nbr f.1 f.2 = nbr e.1 e.2 → x f.1 = true → f = e

theorem eligible_eval (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Bits (6*r)) (e : Port r) :
    (eligible nbr e).eval x = true ↔ IsEligible nbr x e := by
  unfold eligible IsEligible
  rw [Formula.eval,Bool.and_eq_true,all_eval]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro f hn hf
    by_contra hne
    have hm : Formula.neg (.var f.1) ∈
        (edgeNeighbors nbr e).map (fun f => Formula.neg (.var f.1)) := by
      apply List.mem_map.mpr
      exact ⟨f,by simp [edgeNeighbors,hn,hne],rfl⟩
    have := h _ hm
    simp [Formula.eval,hf] at this
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro a ha
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ha
    have hf' : nbr f.1 f.2 = nbr e.1 e.2 ∧ f ≠ e := by simpa [edgeNeighbors] using hf
    have : x f.1 ≠ true := fun ht => hf'.2 (h f hf'.1 ht)
    cases hval : x f.1 <;> simp_all [Formula.eval]

theorem pick_eval (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Bits (6*r)) (e : Port r) :
    (pick nbr e).eval x = true ↔
      IsEligible nbr x e ∧ ∀ p : Fin 13, p < e.2 → ¬IsEligible nbr x (e.1,p) := by
  unfold pick
  rw [Formula.eval,Bool.and_eq_true,eligible_eval,all_eval]
  constructor
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro p hp hel
    have hm : Formula.neg (eligible nbr (e.1,p)) ∈
        (earlierPorts e.2).map (fun j => Formula.neg (eligible nbr (e.1,j))) := by
      exact List.mem_map.mpr ⟨p,by simp [earlierPorts,hp],rfl⟩
    have ht := h _ hm
    change (!(eligible nbr (e.1,p)).eval x) = true at ht
    rw [eligible_eval nbr x (e.1,p) |>.mpr hel] at ht
    contradiction
  · rintro ⟨he,h⟩
    refine ⟨he,?_⟩
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    have hp' : p < e.2 := by simpa [earlierPorts] using hp
    have hn : (eligible nbr (e.1,p)).eval x ≠ true := fun ht => h p hp' ((eligible_eval nbr x _).mp ht)
    change (!(eligible nbr (e.1,p)).eval x) = true
    cases hb : (eligible nbr (e.1,p)).eval x <;> simp_all

theorem eligible_cost (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hdeg : ∀ y : Fin r,
      ((Finset.univ : Finset (Port r)).filter (fun f => nbr f.1 f.2 = y)).card = 78)
    (e : Port r) : (eligible nbr e).cost ≤ 158 := by
  have hl : (edgeNeighbors nbr e).length ≤ 78 := by
    unfold edgeNeighbors
    rw [Finset.length_toList, ← hdeg (nbr e.1 e.2)]
    exact Finset.card_le_card (by intro f hf; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hf ⊢; exact hf.1)
  have h := all_cost ((edgeNeighbors nbr e).map (fun f => Formula.neg (.var f.1))) 1
    (by intro f hf; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf; simp [Formula.cost])
  simp only [List.length_map] at h
  simp only [eligible,Formula.cost]
  omega

theorem pick_cost (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hdeg : ∀ y : Fin r,
      ((Finset.univ : Finset (Port r)).filter (fun f => nbr f.1 f.2 = y)).card = 78)
    (e : Port r) : (pick nbr e).cost ≤ 2240 := by
  have hl : (earlierPorts e.2).length ≤ 13 := by
    unfold earlierPorts
    rw [Finset.length_toList]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have he := eligible_cost nbr hdeg e
  have h := all_cost ((earlierPorts e.2).map (fun j => Formula.neg (eligible nbr (e.1,j)))) 159
    (by intro f hf; obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
        simp only [Formula.cost]; have := eligible_cost nbr hdeg (e.1,p); omega)
  simp only [List.length_map] at h
  simp only [pick,Formula.cost]
  omega

theorem round_circuit :
    ∃ C : ℕ, ∀ (r : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r),
      (∀ y : Fin r,
        ((Finset.univ : Finset (Port r)).filter (fun f => nbr f.1 f.2 = y)).card = 78) →
      ∃ c : Circuit (6*r) ((6*r)*13), c.size ≤ C*r ∧
        ∀ (x : Bits (6*r)) (e : Port r),
          c.eval x (finProdFinEquiv e) = true ↔
            IsEligible nbr x e ∧ ∀ p : Fin 13, p < e.2 → ¬IsEligible nbr x (e.1,p) := by
  refine ⟨174720,?_⟩
  intro r nbr hd
  let fs : Fin ((6*r)*13) → Formula (6*r) := fun j => pick nbr (finProdFinEquiv.symm j)
  obtain ⟨c,hsize,hval⟩ := compile_formulas (inputCircuit (6*r)) fs
  refine ⟨c,?_,?_⟩
  · have sum_le (l : List (Formula (6*r))) (hl : ∀ f ∈ l, f.cost ≤ 2240) :
        (l.map Formula.cost).sum ≤ 2240*l.length := by
      induction l with
      | nil => simp
      | cons f fs ih =>
        have hf := hl f (by simp)
        have hi := ih (fun g hg => hl g (by simp [hg]))
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        rw [Nat.mul_succ]
        omega
    have h := sum_le (List.ofFn fs) (by
      intro f hf
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
      exact pick_cost nbr hd _)
    simp only [List.length_ofFn] at h
    change c.size ≤ 0+((List.ofFn fs).map Formula.cost).sum at hsize
    omega
  · intro x e
    rw [hval, input_eval]
    simp only [fs,Equiv.symm_apply_apply]
    exact pick_eval nbr x e
end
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
def row {n w : ℕ} (x : Bits (n*w)) (a : Fin n) : Bits w :=
  fun k => x (finProdFinEquiv (a,k))
end ParityCircuitProof

open WitnessIsolation.AffineCollapse
namespace ParityCircuitProof
variable {n : Nat}
-- Compare keys from most significant bit to least significant bit.
def lexLE (x : Bits n) : List (Fin n × Fin n) → Bool
  | [] => true
  | (a,b)::ps => if x a = x b then lexLE x ps else !x a

def equalFormula (a b : Fin n) : Formula n :=
  .or (.and (.var a) (.var b)) (.and (.neg (.var a)) (.neg (.var b)))

def lexFormula : List (Fin n × Fin n) → Formula n
  | [] => .lit true
  | (a,b)::ps =>
    .or (.and (.neg (.var a)) (.var b)) (.and (equalFormula a b) (lexFormula ps))

theorem equalFormula_eval (a b : Fin n) (x : Bits n) :
    (equalFormula a b).eval x = (x a == x b) := by
  cases ha : x a <;> cases hb : x b <;> simp [equalFormula,Formula.eval,ha,hb]

theorem lexFormula_eval (x : Bits n) (ps : List (Fin n × Fin n)) :
    (lexFormula ps).eval x = lexLE x ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [lexFormula,Formula.eval,equalFormula_eval,ih,lexLE]
    cases ha : x a <;> cases hb : x b <;> simp [ha,hb]

theorem lexFormula_cost (ps : List (Fin n × Fin n)) :
    (lexFormula ps).cost ≤ 12*ps.length+1 := by
  induction ps with
  | nil => simp [lexFormula, Formula.cost]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simp only [lexFormula, equalFormula, Formula.cost, List.length_cons]
    omega

-- Binary-value interpretation of a list of bit coordinates, big endian.
def binaryValue (x : Bits n) : List (Fin n) → Nat
  | [] => 0
  | a::as => (if x a then 2^as.length else 0)+binaryValue x as

theorem binaryValue_lt (x : Bits n) (as : List (Fin n)) :
    binaryValue x as < 2^as.length := by
  induction as with
  | nil => simp [binaryValue]
  | cons a as ih =>
    simp only [binaryValue,List.length_cons,Nat.pow_succ]
    cases ha : x a <;> simp [ha] <;> omega

theorem lexLE_value (x : Bits n) (ps : List (Fin n × Fin n)) :
    lexLE x ps = true ↔ binaryValue x (ps.map Prod.fst) ≤ binaryValue x (ps.map Prod.snd) := by
  induction ps with
  | nil => simp [lexLE,binaryValue]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have h1 := binaryValue_lt x (ps.map Prod.fst)
    have h2 := binaryValue_lt x (ps.map Prod.snd)
    simp only [List.length_map] at h1 h2
    simp only [lexLE,List.map_cons,binaryValue,List.length_map]
    cases ha : x a <;> cases hb : x b <;> simp [ha,hb,ih] <;> omega

end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def key {w : ℕ} (ks : List (Fin w)) (a : Bits w) : ℕ := binaryValue a ks

def cmpBits {n w : ℕ} (ks : List (Fin w)) (a b : Fin n) (x : Bits (n*w)) : Bool :=
  lexLE x (ks.map fun j => (finProdFinEquiv (a,j),finProdFinEquiv (b,j)))

theorem binary_row {n w : ℕ} (x : Bits (n*w)) (a : Fin n) (ks : List (Fin w)) :
    binaryValue x (ks.map fun j => finProdFinEquiv (a,j)) = key ks (row x a) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [binaryValue,key,row,ih]; rfl

theorem cmpBits_iff {n w : ℕ} (ks : List (Fin w)) (a b : Fin n) (x : Bits (n*w)) :
    cmpBits ks a b x = true ↔ key ks (row x a) ≤ key ks (row x b) := by
  unfold cmpBits
  rw [lexLE_value]
  simp only [List.map_map,Function.comp_def,binary_row]

def switchRows {n w : ℕ} (a b : Fin n) (x : Bits (n*w)) : Bits (n*w) :=
  fun j => let p := finProdFinEquiv.symm j
    row x (if p.1 = a then b else if p.1 = b then a else p.1) p.2

def cmpRows {n w : ℕ} (ks : List (Fin w)) (a b : Fin n) (x : Bits (n*w)) : Bits (n*w) :=
  if cmpBits ks a b x then x else switchRows a b x

def selectFormula {n : ℕ} (cond a b : Fin n) : Formula n :=
  .or (.and (.var cond) (.var a)) (.and (.neg (.var cond)) (.var b))

theorem selectFormula_eval {n : ℕ} (x : Bits n) (c a b : Fin n) :
    (selectFormula c a b).eval x = if x c then x a else x b := by
  cases h : x c <;> simp [selectFormula,Formula.eval,h]

def changedFormula {n w : ℕ} (a b : Fin n) (j : Fin (n*w)) : Formula (n*w+1) :=
  let p := finProdFinEquiv.symm j
  if p.1 = a then selectFormula (Fin.natAdd (n*w) 0) (Fin.castAdd 1 j)
    (Fin.castAdd 1 (finProdFinEquiv (b,p.2)))
  else if p.1 = b then selectFormula (Fin.natAdd (n*w) 0) (Fin.castAdd 1 j)
    (Fin.castAdd 1 (finProdFinEquiv (a,p.2)))
  else .var (Fin.castAdd 1 j)

theorem changed_eval {n w : ℕ} (a b : Fin n) (x : Bits (n*w)) (c : Bits 1)
    (j : Fin (n*w)) :
    (changedFormula a b j).eval (pairBits x c) =
      if c 0 then x j else switchRows a b x j := by
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin (n*w)).surjective j
  simp only [changedFormula,switchRows,Equiv.symm_apply_apply]
  by_cases ha : i = a
  · simp [ha,selectFormula_eval,row]
  · by_cases hb : i = b
    · subst i; simp [ha,selectFormula_eval,row]
    · simp [ha,hb,Formula.eval,row]

theorem sum_ofFn_nat {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

theorem changed_cost {n w : ℕ} (a b : Fin n) :
    ((List.ofFn (changedFormula (w:=w) a b)).map Formula.cost).sum ≤ 8*w := by
  classical
  rw [show ((List.ofFn (changedFormula (w:=w) a b)).map Formula.cost).sum =
      ∑ j : Fin (n*w), (changedFormula (w:=w) a b j).cost by
        rw [List.map_ofFn,sum_ofFn_nat]; rfl]
  have h (j : Fin (n*w)) : (changedFormula (w:=w) a b j).cost ≤
      (if (finProdFinEquiv.symm j).1 = a then 4 else 0) +
      (if (finProdFinEquiv.symm j).1 = b then 4 else 0) := by
    unfold changedFormula selectFormula
    split <;> split <;> simp_all [Formula.cost]
  apply (Finset.sum_le_sum fun j _ => h j).trans
  rw [Finset.sum_add_distrib]
  have hs (a : Fin n) : (∑ j : Fin (n*w), if (finProdFinEquiv.symm j).1 = a then (4:ℕ) else 0) = 4*w := by
    have hEq := Equiv.sum_comp (finProdFinEquiv : Fin n × Fin w ≃ Fin (n*w))
      (fun j => if (finProdFinEquiv.symm j).1 = a then (4:ℕ) else 0)
    rw [← hEq]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have he (i : Fin n) : (∑ j : Fin w, if i = a then (4:ℕ) else 0) = (if i = a then 4*w else 0) := by
      by_cases hi : i = a <;> simp [hi,Nat.mul_comm]
    simp_rw [he]
    simp [Finset.sum_ite_eq']
  rw [hs a,hs b]
  omega

theorem compare_circuit (n w : ℕ) (ks : List (Fin w)) (a b : Fin n) :
    ∃ c : Circuit (n*w) (n*w), c.size ≤ 12*ks.length+1+8*w ∧
      ∀ x : Bits (n*w), c.eval x = cmpRows ks a b x := by
  let fs : Fin 1 → Formula (n*w) :=
    fun _ => lexFormula (ks.map fun j => (finProdFinEquiv (a,j),finProdFinEquiv (b,j)))
  obtain ⟨d,hd,he⟩ := compile_formulas (inputCircuit (n*w)) fs
  let pre := retainInput d
  obtain ⟨c,hc,hce⟩ := compile_formulas pre (changedFormula a b)
  have hs := changed_cost (w:=w) a b
  have hb := lexFormula_cost (ks.map fun j => (finProdFinEquiv (a,j),finProdFinEquiv (b,j)))
  simp only [List.length_map] at hb
  have hd' : d.size ≤ 12*ks.length+1 := by
    have hi : (inputCircuit (n*w)).size = 0 := rfl
    simp [fs,hi] at hd
    omega
  refine ⟨c,?_,?_⟩
  · change c.size ≤ d.size + _ at hc
    omega
  · intro x
    funext j
    rw [hce,retain_eval,changed_eval,he,input_eval,cmpRows]
    simp [fs,lexFormula_eval,cmpBits]
    split <;> simp_all

def runComparators {n w : ℕ} (ks : List (Fin w)) (ps : List (Fin n × Fin n)) (x : Bits (n*w)) :
    Bits (n*w) := ps.foldl (fun y p => cmpRows ks p.1 p.2 y) x

theorem runComparators_circuit (n w : ℕ) (ks : List (Fin w)) (ps : List (Fin n × Fin n)) :
    ∃ c : Circuit (n*w) (n*w), c.size ≤ (12*ks.length+1+8*w)*ps.length ∧
      ∀ x, c.eval x = runComparators ks ps x := by
  induction ps with
  | nil => exact ⟨inputCircuit _,by rfl,fun x => input_eval _ x⟩
  | cons p ps ih =>
    obtain ⟨d,hd,he⟩ := compare_circuit n w ks p.1 p.2
    obtain ⟨c,hc,hce⟩ := ih
    refine ⟨compose d c,?_,?_⟩
    · rw [compose_size,List.length_cons,Nat.mul_succ]
      omega
    · intro x
      rw [compose_eval,hce,he]
      rfl

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section
variable {n w : ℕ}

def keyRows (ks : List (Fin w)) (x : Bits (n*w)) : Fin n → ℕ :=
  fun a => key ks (row x a)

def cmpNat (a b : Fin n) (x : Fin n → ℕ) : Fin n → ℕ :=
  fun i => if i=a then min (x a) (x b) else if i=b then max (x a) (x b) else x i

theorem switch_row (a b i : Fin n) (x : Bits (n*w)) :
    row (switchRows a b x) i = row x (Equiv.swap a b i) := by
  funext k
  simp only [row,switchRows,Equiv.symm_apply_apply]
  by_cases ha : i=a
  · subst i; simp
  · by_cases hb : i=b
    · subst i; simp [ha,Equiv.swap_apply_right]
    · simp [ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem cmp_key (ks : List (Fin w)) (a b : Fin n) (x : Bits (n*w)) :
    keyRows ks (cmpRows ks a b x) = cmpNat a b (keyRows ks x) := by
  funext i
  by_cases h : cmpBits ks a b x = true
  · have hle := (cmpBits_iff ks a b x).mp h
    simp only [cmpRows,h,if_true, keyRows, cmpNat]
    by_cases ha : i=a
    · subst i; simp [min_eq_left hle]
    · by_cases hb : i=b
      · subst i; simp [ha,max_eq_right hle]
      · simp [ha,hb]
  · have hgt : key ks (row x b) < key ks (row x a) :=
      lt_of_not_ge (fun hh => h ((cmpBits_iff ks a b x).mpr hh))
    have hne : a ≠ b := by intro hab; subst b; exact (lt_irrefl _ hgt)
    rw [cmpRows,if_neg h]
    simp only [keyRows,cmpNat,switch_row]
    by_cases ha : i=a
    · subst i; simp [min_eq_right hgt.le]
    · by_cases hb : i=b
      · subst i; simp [ha,max_eq_left hgt.le]
      · simp [ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem run_key (ks : List (Fin w)) (ps : List (Fin n × Fin n)) (x : Bits (n*w)) :
    keyRows ks (runComparators ks ps x) = ps.foldl (fun y p => cmpNat p.1 p.2 y) (keyRows ks x) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    change keyRows ks (runComparators ks ps (cmpRows ks p.1 p.2 x)) = _
    rw [ih,cmp_key]
    rfl

theorem run_perm (ks : List (Fin w)) (ps : List (Fin n × Fin n)) (x : Bits (n*w)) :
    ∃ e : Equiv.Perm (Fin n), ∀ a, row (runComparators ks ps x) a = row x (e a) := by
  induction ps generalizing x with
  | nil => exact ⟨Equiv.refl _,fun _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨e,he⟩ := ih (cmpRows ks p.1 p.2 x)
    by_cases h : cmpBits ks p.1 p.2 x = true
    · refine ⟨e,?_⟩
      intro a
      exact (he a).trans (by simp [cmpRows,h])
    · refine ⟨e.trans (Equiv.swap p.1 p.2),?_⟩
      intro a
      exact (he a).trans (by simp [cmpRows,h,switch_row])

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof AKSSorting.Core
namespace ParityCircuitProof
noncomputable section

theorem cmpNat_exchange {n : ℕ} (a b : Fin n) (x : Fin n → ℕ) :
    cmpNat a b x = compareExchange a b x := by
  funext j
  by_cases hab : a=b
  · subst b
    by_cases hj : j=a <;> simp [cmpNat,compareExchange,Function.update_apply,hj]
  · by_cases ha : j=a
    · subst j; simp [cmpNat,compareExchange,Function.update_apply,hab]
    · by_cases hb : j=b
      · subst j; simp [cmpNat,compareExchange,Function.update_apply,ha]
      · simp [cmpNat,compareExchange,Function.update_apply,ha,hb]

theorem fold_flatten_eval {n : ℕ} (ls : List (List (Fin n × Fin n))) (x : Fin n → ℕ) :
    ls.flatten.foldl (fun y p => cmpNat p.1 p.2 y) x =
      ls.foldl (fun y L => ComparatorNetwork.evalLayer L y) x := by
  induction ls generalizing x with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatten_cons,List.foldl_append,List.foldl_cons]
    rw [ih]
    simp [ComparatorNetwork.evalLayer,cmpNat_exchange]

theorem key_foldl_acc {w : ℕ} (x : Bits w) (ks : List (Fin w)) (s : ℕ) :
    ks.foldl (fun r a => 2*r+(if x a then 1 else 0)) s =
      2^ks.length*s+binaryValue x ks := by
  induction ks generalizing s with
  | nil => simp [binaryValue]
  | cons a ks ih =>
    rw [List.foldl_cons,ih]
    simp only [binaryValue,List.length_cons,pow_succ]
    cases h : x a <;> simp [h,Nat.mul_add,Nat.mul_assoc] <;> omega

theorem key_foldl {w : ℕ} (ks : List (Fin w)) (x : Bits w) :
    key ks x = ks.foldl (fun r a => 2*r+(if x a then 1 else 0)) 0 := by
  rw [key_foldl_acc]
  simp [key]

theorem aks_record_sort
    (haks : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∃ N : ComparatorNetwork n,
      (N.depth : ℝ) ≤ c * Real.logb 2 n ∧
      (N.size : ℝ) ≤ c * n * Real.logb 2 n ∧ N.Sorts) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (n w : ℕ) (ks : List (Fin w)),
      ∃ c : Circuit (n*w) (n*w),
        c.size ≤ K*(12*ks.length+1+8*w)*n*(Nat.clog 2 n) ∧
        ∀ x : Bits (n*w),
          Monotone (keyRows ks (c.eval x)) ∧
          ∃ e : Equiv.Perm (Fin n), ∀ a, row (c.eval x) a = row x (e a) := by
  obtain ⟨C,hC,haks⟩ := haks
  obtain ⟨K,hK⟩ := exists_nat_gt C
  refine ⟨K,by exact_mod_cast lt_trans hC hK,?_⟩
  intro n w ks
  by_cases hn : 2 ≤ n
  · obtain ⟨N,_,hs,hN⟩ := haks n hn
    obtain ⟨c,hc,he⟩ := runComparators_circuit n w ks N.layers.flatten
    have hlog : Real.logb 2 (n:ℝ) ≤ (Nat.clog 2 n : ℝ) := by
      rw [← Real.natCeil_logb_natCast 2 n]
      exact Nat.le_ceil _
    have hg : (N.size : ℝ) ≤ (K:ℝ)*(n:ℝ)*(Nat.clog 2 n : ℝ) := calc
      _ ≤ C * n * Real.logb 2 n := hs
      _ ≤ C*n*(Nat.clog 2 n : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ (K:ℝ)*n*(Nat.clog 2 n : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK.le (by positivity)) (by positivity)
    have hg' : N.size ≤ K*n*Nat.clog 2 n := by exact_mod_cast hg
    have hlen : N.layers.flatten.length = N.size := by simp [ComparatorNetwork.size,List.length_flatten]
    refine ⟨c,?_,?_⟩
    · rw [hlen] at hc
      apply hc.trans
      have hh := Nat.mul_le_mul_left (12*ks.length+1+8*w) hg'
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh
    · intro x
      rw [he]
      refine ⟨?_,run_perm ks N.layers.flatten x⟩
      rw [run_key,fold_flatten_eval]
      exact hN ℕ (keyRows ks x)
  · refine ⟨inputCircuit _,by simp [inputCircuit,Circuit.size],?_⟩
    intro x
    rw [input_eval]
    refine ⟨?_,⟨Equiv.refl _,fun _ => rfl⟩⟩
    intro a b _
    have hab : a=b := by apply Fin.ext; have := a.isLt; have := b.isLt; omega
    rw [hab]

end
end ParityCircuitProof

open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels
theorem solution :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (n w : ℕ) (ks : List (Fin w)),
      ∃ c : BoolCircuit (n*w) (n*w),
        c.size ≤ K*(12*ks.length+1+8*w)*n*(Nat.clog 2 n) ∧
        ∀ x : Qubits (n*w),
          Monotone (fun a : Fin n => ks.foldl (fun r j =>
            2*r+(if c.eval x (finProdFinEquiv (a,j)) then 1 else 0)) (0:ℕ)) ∧
          ∃ e : Equiv.Perm (Fin n), ∀ (a : Fin n) (k : Fin w),
            c.eval x (finProdFinEquiv (a,k)) = x (finProdFinEquiv (e a,k)) := by
  obtain ⟨K,hK,h⟩ := ParityCircuitProof.aks_record_sort AKSSorting.Core.aks_sorting_network_log_depth
  refine ⟨K,hK,?_⟩
  intro n w ks
  obtain ⟨c,hc,he⟩ := h n w ks
  refine ⟨c,hc,?_⟩
  intro x
  obtain ⟨hm,e,heq⟩ := he x
  refine ⟨?_,e,?_⟩
  · intro a b hab
    have h := hm hab
    change ParityCircuitProof.key ks (ParityCircuitProof.row (c.eval x) a) ≤
      ParityCircuitProof.key ks (ParityCircuitProof.row (c.eval x) b) at h
    rw [ParityCircuitProof.key_foldl,ParityCircuitProof.key_foldl] at h
    change Nat.le (ks.foldl (fun r j => 2*r+(if c.eval x (finProdFinEquiv (a,j)) then 1 else 0)) 0)
      (ks.foldl (fun r j => 2*r+(if c.eval x (finProdFinEquiv (b,j)) then 1 else 0)) 0)
    exact h
  · intro a k
    exact congrFun (heq a) k
