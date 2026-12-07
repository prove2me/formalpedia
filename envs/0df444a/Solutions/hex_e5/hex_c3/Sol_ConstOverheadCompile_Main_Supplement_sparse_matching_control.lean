-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.sparse_matching_control
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T08:41:38.285732+00:00
-- url     : https://prove2.me/submissions/0eb02dd5-c81c-4117-917f-92aeac4105b1

import Mathlib
import Theorems.hex_87.hex_17.Thm_ConstOverheadCompile_Main_Supplement_unique_neighbor_round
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


open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
open scoped BigOperators

namespace ParityCircuitProof
noncomputable section

variable {r : ℕ}
abbrev StateWidth (r : ℕ) := 6*r + (6*r)*13
abbrev Marks (r : ℕ) := Bits (6*r)
abbrev MatchState (r : ℕ) := Bits (StateWidth r)

def mark (s : MatchState r) (a : Fin (6*r)) : Bool :=
  s (Fin.castAdd ((6*r)*13) a)

def recorded (s : MatchState r) (e : Port r) : Bool :=
  s (Fin.natAdd (6*r) (finProdFinEquiv e))

def start (x : Marks r) : MatchState r := Fin.addCases x (fun _ => false)

def picks (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r) (e : Port r) : Bool :=
  (pick nbr e).eval (mark s)

def anyPick (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r) (a : Fin (6*r)) : Bool :=
  (List.ofFn fun p : Fin 13 => picks nbr s (a,p)).any id

def step (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r) : MatchState r :=
  Fin.addCases (fun a => mark s a && !anyPick nbr s a)
    (fun j => let e : Port r := finProdFinEquiv.symm j
              recorded s e || picks nbr s e)

@[simp] theorem mark_start (x : Marks r) (a : Fin (6*r)) : mark (start x) a = x a := by
  simp [mark,start]
@[simp] theorem recorded_start (x : Marks r) (e : Port r) :
    recorded (start x) e = false := by simp [recorded,start]
@[simp] theorem mark_step (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r) (a : Fin (6*r)) :
    mark (step nbr s) a = (mark s a && !anyPick nbr s a) := by simp [mark,step]
@[simp] theorem recorded_step (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r) (e : Port r) :
    recorded (step nbr s) e = (recorded s e || picks nbr s e) := by
  unfold recorded step
  rw [Fin.addCases_right]
  simp only [Equiv.symm_apply_apply, recorded]
theorem anyPick_iff (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r) (a : Fin (6*r)) :
    anyPick nbr s a = true ↔ ∃ p : Fin 13, picks nbr s (a,p) = true := by
  unfold anyPick
  rw [List.any_eq_true]
  simp only [List.mem_ofFn, id_eq]
  aesop

theorem picks_iff (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r) (e : Port r) :
    picks nbr s e = true ↔ IsEligible nbr (mark s) e ∧
      ∀ p : Fin 13, p < e.2 → ¬IsEligible nbr (mark s) (e.1,p) :=
  pick_eval _ _ _

theorem eligible_has_pick (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r) (a : Fin (6*r))
    (h : ∃ p : Fin 13, IsEligible nbr (mark s) (a,p)) :
    ∃ p : Fin 13, picks nbr s (a,p) = true := by
  classical
  let P := (Finset.univ : Finset (Fin 13)).filter (fun p => IsEligible nbr (mark s) (a,p))
  have hP : P.Nonempty := by
    obtain ⟨p,hp⟩ := h
    exact ⟨p,by simp [P,hp]⟩
  let p := P.min' hP
  have hp : p ∈ P := Finset.min'_mem _ _
  refine ⟨p,(picks_iff nbr s (a,p)).mpr ⟨(Finset.mem_filter.mp hp).2,?_⟩⟩
  intro j hj hje
  have hm : j ∈ P := by simp [P,hje]
  exact (not_le_of_gt hj) (Finset.min'_le P j hm)

theorem new_pick_marked (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r)
    (e : Port r) (he : picks nbr s e = true) : mark s e.1 = true :=
  ((picks_iff nbr s e).mp he).1.1

theorem new_pick_stops (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r)
    (e : Port r) (he : picks nbr s e = true) : mark (step nbr s) e.1 = false := by
  rw [mark_step,(anyPick_iff nbr s e.1).mpr ⟨e.2,he⟩]
  simp

theorem pick_sink_unique (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r)
    (e f : Port r) (he : picks nbr s e = true) (hf : mark s f.1 = true)
    (h : nbr f.1 f.2 = nbr e.1 e.2) : f = e :=
  ((picks_iff nbr s e).mp he).1.2 f h hf

theorem pick_source_unique (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r)
    (e f : Port r) (he : picks nbr s e = true) (hf : picks nbr s f = true)
    (h : e.1 = f.1) : e = f := by
  obtain ⟨a,p⟩ := e
  obtain ⟨b,q⟩ := f
  simp only at h
  subst b
  rcases lt_trichotomy p q with hp | hp | hp
  · exact False.elim (((picks_iff nbr s (a,q)).mp hf).2 p hp ((picks_iff nbr s (a,p)).mp he).1)
  · subst q; rfl
  · exact False.elim (((picks_iff nbr s (a,p)).mp he).2 q hp ((picks_iff nbr s (a,q)).mp hf).1)

structure MatchInv (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Marks r) (s : MatchState r) : Prop where
  active_original : ∀ a, mark s a = true → x a = true
  chosen_original : ∀ e, recorded s e = true → x e.1 = true ∧ mark s e.1 = false
  cover : ∀ a, x a = true → mark s a = true ∨ ∃ p : Fin 13, recorded s (a,p) = true
  uniq_left : ∀ (e f : Port r), recorded s e = true → recorded s f = true → e.1 = f.1 → e = f
  uniq_right : ∀ (e f : Port r), recorded s e = true → recorded s f = true → nbr e.1 e.2 = nbr f.1 f.2 → e = f
  no_active : ∀ (e f : Port r), recorded s e = true → mark s f.1 = true → nbr e.1 e.2 ≠ nbr f.1 f.2

theorem inv_start (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Marks r) :
    MatchInv nbr x (start x) := by
  constructor <;> simp

theorem mark_step_sub (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r) (a : Fin (6*r))
    (h : mark (step nbr s) a = true) : mark s a = true := by
  rw [mark_step,Bool.and_eq_true] at h
  exact h.1

theorem inv_step (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Marks r) (s : MatchState r)
    (h : MatchInv nbr x s) : MatchInv nbr x (step nbr s) := by
  constructor
  · intro a ha
    exact h.active_original a (mark_step_sub nbr s a ha)
  · intro e he
    rw [recorded_step,Bool.or_eq_true] at he
    rcases he with he | he
    · obtain ⟨hx,hm⟩ := h.chosen_original e he
      refine ⟨hx,?_⟩
      rw [mark_step,hm]; rfl
    · exact ⟨h.active_original _ (new_pick_marked nbr s e he),new_pick_stops nbr s e he⟩
  · intro a ha
    rcases h.cover a ha with hm | ⟨p,hp⟩
    · by_cases hpk : anyPick nbr s a = true
      · obtain ⟨p,hp⟩ := (anyPick_iff nbr s a).mp hpk
        exact Or.inr ⟨p,by rw [recorded_step,hp]; simp⟩
      · left
        rw [mark_step,hm]
        cases hb : anyPick nbr s a <;> simp_all
    · exact Or.inr ⟨p,by rw [recorded_step,hp]; rfl⟩
  · intro e f he hf hl
    rw [recorded_step,Bool.or_eq_true] at he hf
    rcases he with he|he <;> rcases hf with hf|hf
    · exact h.uniq_left e f he hf hl
    · have h1 := (h.chosen_original e he).2
      rw [hl,new_pick_marked nbr s f hf] at h1
      contradiction
    · have h1 := (h.chosen_original f hf).2
      rw [← hl,new_pick_marked nbr s e he] at h1
      contradiction
    · exact pick_source_unique nbr s e f he hf hl
  · intro e f he hf hr
    rw [recorded_step,Bool.or_eq_true] at he hf
    rcases he with he|he <;> rcases hf with hf|hf
    · exact h.uniq_right e f he hf hr
    · exact False.elim (h.no_active e f he (new_pick_marked nbr s f hf) hr)
    · exact False.elim (h.no_active f e hf (new_pick_marked nbr s e he) hr.symm)
    · exact (pick_sink_unique nbr s e f he (new_pick_marked nbr s f hf) hr.symm).symm
  · intro e f he hf hr
    rw [recorded_step,Bool.or_eq_true] at he
    have hm := mark_step_sub nbr s f.1 hf
    rcases he with he|he
    · exact h.no_active e f he hm hr
    · have hef := pick_sink_unique nbr s e f he hm hr.symm
      subst f
      rw [new_pick_stops nbr s e he] at hf
      contradiction

def activeSet (s : MatchState r) : Finset (Fin (6*r)) :=
  Finset.univ.filter (fun a => mark s a)

theorem active_step_subset (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r) :
    activeSet (step nbr s) ⊆ activeSet s := by
  intro a ha
  simp [activeSet] at ha ⊢
  exact ha.1

theorem active_half (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r)
    (hexp : 11*(activeSet s).card ≤
      ((activeSet s).biUnion fun i => Finset.univ.image (nbr i)).card) :
    2*(activeSet (step nbr s)).card ≤ (activeSet s).card := by
  obtain ⟨G,P,hG,hcard,huniq⟩ :=
    ConstOverheadCompile.Main.Supplement.unique_neighbor_round r nbr (activeSet s) hexp
  have hsub : activeSet (step nbr s) ⊆ activeSet s \ G := by
    intro a ha
    refine Finset.mem_sdiff.mpr ⟨active_step_subset nbr s ha,?_⟩
    intro hg
    have hel : IsEligible nbr (mark s) (a,P a) := by
      refine ⟨by simpa [activeSet] using hG hg,?_⟩
      intro e he hm
      have h := huniq a hg e.1 (by simpa [activeSet] using hm) e.2 he.symm
      exact Prod.ext h.1 h.2
    obtain ⟨p,hp⟩ := eligible_has_pick nbr s a ⟨P a,hel⟩
    have ht : mark (step nbr s) a = true := by simpa [activeSet] using ha
    rw [new_pick_stops nbr s (a,p) hp] at ht
    contradiction
  have h := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hG] at h
  have hg := Finset.card_le_card hG
  omega


def Formula.rename {n m : ℕ} (f : Fin n → Fin m) : Formula n → Formula m
  | .var j => .var (f j)
  | .lit b => .lit b
  | .neg a => .neg (rename f a)
  | .and a b => .and (rename f a) (rename f b)
  | .or a b => .or (rename f a) (rename f b)

@[simp] theorem rename_cost {n m : ℕ} (f : Fin n → Fin m) (a : Formula n) :
    (a.rename f).cost = a.cost := by
  induction a <;> simp [Formula.rename, Formula.cost, *]

@[simp] theorem rename_eval {n m : ℕ} (f : Fin n → Fin m) (a : Formula n) (x : Bits m) :
    (a.rename f).eval x = a.eval (x ∘ f) := by
  induction a <;> simp [Formula.rename, Formula.eval, *]

def stepFormula (nbr : Fin (6*r) → Fin 13 → Fin r) : Fin (StateWidth r) → Formula (StateWidth r) :=
  Fin.addCases
    (fun a => .and (.var (Fin.castAdd ((6*r)*13) a))
      (Formula.all (List.ofFn fun p : Fin 13 => .neg ((pick nbr (a,p)).rename (Fin.castAdd ((6*r)*13))))))
    (fun j => .or (.var (Fin.natAdd (6*r) j))
      ((pick nbr (finProdFinEquiv.symm j)).rename (Fin.castAdd ((6*r)*13))))

theorem stepFormula_eval (nbr : Fin (6*r) → Fin 13 → Fin r) (s : MatchState r)
    (j : Fin (StateWidth r)) : (stepFormula nbr j).eval s = step nbr s j := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp only [stepFormula, step, Fin.addCases_left, Formula.eval]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [all_eval]
    simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, Formula.eval, rename_eval]
    change (∀ p : Fin 13, (!picks nbr s (a,p)) = true) ↔ (!anyPick nbr s a) = true
    simp only [Bool.not_eq_true' ]
    constructor
    · intro h
      by_cases ht : anyPick nbr s a = true
      · obtain ⟨p,hp⟩ := (anyPick_iff nbr s a).mp ht
        exact False.elim (by have hh := h p; rw [hp] at hh; contradiction)
      · cases hval : anyPick nbr s a <;> simp_all
    · intro h p
      by_cases hp : picks nbr s (a,p) = true
      · have ht := (anyPick_iff nbr s a).mpr ⟨p,hp⟩
        rw [ht] at h
        contradiction
      · cases hval : picks nbr s (a,p) <;> simp_all
  · simp only [stepFormula, step, Fin.addCases_right, Formula.eval, rename_eval, recorded, picks,
      mark, Function.comp_def, Equiv.apply_symm_apply]
    rfl

theorem stepFormula_cost (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) (j : Fin (StateWidth r)) :
    (stepFormula nbr j).cost ≤ 30000 := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp only [stepFormula, Fin.addCases_left, Formula.cost, Nat.zero_add]
    have h := all_cost (List.ofFn fun p : Fin 13 =>
      Formula.neg ((pick nbr (a,p)).rename (Fin.castAdd ((6*r)*13)))) 2241 (by
        intro f hf
        obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hf
        simp only [Formula.cost,rename_cost]
        have := pick_cost nbr hd (a,p)
        omega)
    simp only [List.length_ofFn] at h
    omega
  · simp only [stepFormula, Fin.addCases_right, Formula.cost, rename_cost, Nat.zero_add]
    have := pick_cost nbr hd (finProdFinEquiv.symm b)
    omega

def run (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Marks r) : ℕ → MatchState r
  | 0 => start x
  | t+1 => step nbr (run nbr x t)

theorem run_inv (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Marks r) (t : ℕ) :
    MatchInv nbr x (run nbr x t) := by
  induction t with
  | zero => exact inv_start nbr x
  | succ t ih => exact inv_step nbr x _ ih

theorem run_empty (nbr : Fin (6*r) → Fin 13 → Fin r) (x : Marks r)
    (hexp : ∀ S : Finset (Fin (6*r)), S ⊆ (activeSet (start x)) →
      11*S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card)
    (t : ℕ) (ht : 6*r < 2^t) :
    activeSet (run nbr x t) = ∅ := by
  have h : ∀ k : ℕ, 2^k * (activeSet (run nbr x k)).card ≤ 6*r := by
    intro k
    induction k with
    | zero => simpa [run] using (Finset.card_le_univ (activeSet (start x)))
    | succ k ih =>
      have hs : activeSet (run nbr x k) ⊆ activeSet (start x) := by
        intro a ha
        simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [mark_start]
        exact (run_inv nbr x k).active_original a ha
      have hh := active_half nbr (run nbr x k) (hexp _ hs)
      change 2^ (k+1) * (activeSet (step nbr (run nbr x k))).card ≤ 6*r
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hh).trans ih
  apply Finset.card_eq_zero.mp
  by_contra hn
  have hh := Nat.mul_le_mul_left (2^t) (show 1 ≤ (activeSet (run nbr x t)).card by omega)
  simp only [Nat.mul_one] at hh
  exact (not_lt_of_ge (hh.trans (h t))) ht


theorem formula_sum_le {k m : ℕ} (fs : Fin m → Formula k) (B : ℕ)
    (hb : ∀ j, (fs j).cost ≤ B) :
    ((List.ofFn fs).map Formula.cost).sum ≤ B*m := by
  have h (l : List (Formula k)) (hl : ∀ a ∈ l, a.cost ≤ B) :
      (l.map Formula.cost).sum ≤ B*l.length := by
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha := hl a (by simp)
      have hs := ih (fun f hf => hl f (by simp [hf]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.mul_succ]
      omega
  simpa using h (List.ofFn fs) (by intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; exact hb j)

theorem run_circuit (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) (t : ℕ) :
    ∃ c : Circuit (6*r) (StateWidth r), c.size ≤ 2520000*r*(t+1) ∧
      ∀ x : Marks r, c.eval x = run nbr x t := by
  induction t with
  | zero =>
    let fs : Fin (StateWidth r) → Formula (6*r) := Fin.addCases Formula.var (fun _ => .lit false)
    obtain ⟨c,hc,he⟩ := compile_formulas (inputCircuit (6*r)) fs
    have hb := formula_sum_le fs 1 (by intro j; refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp [fs,Formula.cost])
    refine ⟨c,?_,?_⟩
    · change c.size ≤ 0+_ at hc
      simp only [Nat.one_mul] at hb
      simp only [Nat.zero_add,Nat.mul_one]
      unfold StateWidth at hb
      omega
    · intro x
      funext j
      rw [he,input_eval]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp [fs,run,start,Formula.eval]
  | succ t ih =>
    obtain ⟨c,hc,he⟩ := ih
    obtain ⟨d,hd',hv⟩ := compile_formulas c (stepFormula nbr)
    have hb := formula_sum_le (stepFormula nbr) 30000 (stepFormula_cost nbr hd)
    have hb' : 30000*StateWidth r = 2520000*r := by unfold StateWidth; omega
    rw [hb'] at hb
    refine ⟨d,?_,?_⟩
    · rw [show t+1+1 = (t+1).succ by rfl, Nat.mul_succ]
      omega
    · intro x
      funext j
      rw [hv,he,stepFormula_eval]
      rfl

theorem matching_control (r : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) :
    ∃ c : Circuit (6*r) ((6*r)*13), c.size ≤ 2520000*r*(Nat.clog 2 (6*r)+2) ∧
      ∀ x : Marks r,
      (∀ S : Finset (Fin (6*r)), (∀ a ∈ S, x a = true) →
        11*S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card) →
      (∀ a, x a = true ↔ ∃ p : Fin 13, c.eval x (finProdFinEquiv (a,p)) = true) ∧
      (∀ e f : Port r, c.eval x (finProdFinEquiv e) = true → c.eval x (finProdFinEquiv f) = true →
        (e.1 = f.1 ∨ nbr e.1 e.2 = nbr f.1 f.2) → e = f) := by
  let t := Nat.clog 2 (6*r)+1
  obtain ⟨c,hc,he⟩ := run_circuit nbr hd t
  let d : Circuit (6*r) ((6*r)*13) := ⟨c.gates,c.valid,fun j => c.outputs (Fin.natAdd (6*r) j),
    fun j => c.outputs_valid _⟩
  refine ⟨d,hc,?_⟩
  intro x hx
  have ht : 6*r < 2^t := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) (6*r)
    unfold t
    rw [pow_succ]
    have hp : 0 < 2^Nat.clog 2 (6*r) := by exact Nat.pow_pos (by decide)
    omega
  have hemp := run_empty nbr x (by
    intro S hs
    apply hx S
    intro a ha
    have hh := hs ha
    simpa [activeSet] using hh) t ht
  have hi := run_inv nbr x t
  have hrec (e : Port r) : d.eval x (finProdFinEquiv e) = recorded (run nbr x t) e := by
    change c.eval x (Fin.natAdd (6*r) (finProdFinEquiv e)) = _
    rw [he]
    rfl
  constructor
  · intro a
    constructor
    · intro ha
      rcases hi.cover a ha with hm|h
      · have hm' : a ∈ activeSet (run nbr x t) := by simp [activeSet,hm]
        rw [hemp] at hm'
        simp at hm'
      · obtain ⟨p,hp⟩ := h
        exact ⟨p,by rw [hrec,hp]⟩
    · rintro ⟨p,hp⟩
      rw [hrec] at hp
      exact (hi.chosen_original (a,p) hp).1
  · intro e f he hf h
    rw [hrec] at he hf
    exact h.elim (hi.uniq_left e f he hf) (hi.uniq_right e f he hf)

end
end ParityCircuitProof

open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels
theorem solution (r : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset ((Fin (6*r) × Fin 13))).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) :
    ∃ c : BoolCircuit (6*r) ((6*r)*13), c.size ≤ 2520000*r*(Nat.clog 2 (6*r)+2) ∧
      ∀ x : Qubits (6*r),
      (∀ S : Finset (Fin (6*r)), (∀ a ∈ S, x a = true) →
        11*S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card) →
      (∀ a, x a = true ↔ ∃ p : Fin 13, c.eval x (finProdFinEquiv (a,p)) = true) ∧
      (∀ e f : (Fin (6*r) × Fin 13), c.eval x (finProdFinEquiv e) = true → c.eval x (finProdFinEquiv f) = true →
        (e.1 = f.1 ∨ nbr e.1 e.2 = nbr f.1 f.2) → e = f) := by
  exact ParityCircuitProof.matching_control r nbr hd
