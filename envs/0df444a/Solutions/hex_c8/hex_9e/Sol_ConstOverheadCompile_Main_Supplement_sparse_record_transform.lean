-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.sparse_record_transform
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T18:00:37.977764+00:00
-- url     : https://prove2.me/submissions/430fca8a-2130-4cbd-8632-c2f6b47071a0

import Mathlib
import Theorems.hex_60.hex_1b.Thm_SATotalCoeffLB_L15_lossless_expander_exists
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

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section
variable {r n w : ℕ}
abbrev Flags (r : ℕ) := Bits ((6*r)*13)
abbrev Records (n w : ℕ) := Fin n → Fin w → Bool
abbrev RouteInput (r n w : ℕ) := Bits ((6*r)*13+n*w)

def flag (x : RouteInput r n w) (e : Port r) : Bool :=
  x (Fin.castAdd (n*w) (finProdFinEquiv e))
def record (x : RouteInput r n w) (a : Fin n) (k : Fin w) : Bool :=
  x (Fin.natAdd ((6*r)*13) (finProdFinEquiv (a,k)))

def incoming (nbr : Fin (6*r) → Fin 13 → Fin r) (b : Fin r) : List (Port r) :=
  ((Finset.univ : Finset (Port r)).filter (fun e => nbr e.1 e.2 = b)).toList

def Formula.any {n : ℕ} : List (Formula n) → Formula n
  | [] => .lit false
  | a::as => .or a (any as)

theorem any_eval {n : ℕ} (x : Bits n) (fs : List (Formula n)) :
    (Formula.any fs).eval x = true ↔ ∃ f ∈ fs, f.eval x = true := by
  induction fs with
  | nil => simp [Formula.any, Formula.eval]
  | cons a as ih => simp [Formula.any, Formula.eval, ih]

theorem any_cost {n : ℕ} (fs : List (Formula n)) (k : ℕ)
    (hk : ∀ f ∈ fs, f.cost ≤ k) :
    (Formula.any fs).cost ≤ 1+(k+1)*fs.length := by
  induction fs with
  | nil => simp [Formula.any, Formula.cost]
  | cons f fs ih =>
    have hf := hk f (by simp)
    have hi := ih (fun g hg => hk g (by simp [hg]))
    simp only [Formula.any,Formula.cost,List.length_cons]
    rw [Nat.mul_succ]
    omega

def forwardFormula (nbr : Fin (6*r) → Fin 13 → Fin r) (b : Fin r) (k : Fin w) :
    Formula ((6*r)*13+(6*r)*w) :=
  Formula.any ((incoming nbr b).map fun e =>
    .and (.var (Fin.castAdd ((6*r)*w) (finProdFinEquiv e)))
      (.var (Fin.natAdd ((6*r)*13) (finProdFinEquiv (e.1,k)))))

theorem forward_eval (nbr : Fin (6*r) → Fin 13 → Fin r) (x : RouteInput r (6*r) w)
    (b : Fin r) (k : Fin w) :
    (forwardFormula nbr b k).eval x = true ↔
      ∃ e : Port r, nbr e.1 e.2 = b ∧ flag x e = true ∧ record x e.1 k = true := by
  unfold forwardFormula
  rw [any_eval]
  simp only [List.mem_map, exists_exists_and_eq_and, Formula.eval, Bool.and_eq_true]
  constructor
  · rintro ⟨e,he,hf,hv⟩
    exact ⟨e,by simpa [incoming] using he,hf,hv⟩
  · rintro ⟨e,he,hf,hv⟩
    exact ⟨e,by simp [incoming,he],hf,hv⟩

theorem forward_cost (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) (b : Fin r) (k : Fin w) :
    (forwardFormula nbr b k).cost ≤ 157 := by
  unfold forwardFormula
  have h := any_cost ((incoming nbr b).map fun e =>
    Formula.and (.var (Fin.castAdd ((6*r)*w) (finProdFinEquiv e)))
      (.var (Fin.natAdd ((6*r)*13) (finProdFinEquiv (e.1,k))))) 1 (by
        intro a ha
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
        simp [Formula.cost])
  simpa [incoming,hd] using h

def backwardFormula (nbr : Fin (6*r) → Fin 13 → Fin r) (a : Fin (6*r)) (k : Fin w) :
    Formula ((6*r)*13+r*w) :=
  Formula.any (List.ofFn fun p : Fin 13 =>
    .and (.var (Fin.castAdd (r*w) (finProdFinEquiv (a,p))))
      (.var (Fin.natAdd ((6*r)*13) (finProdFinEquiv (nbr a p,k)))))

theorem backward_eval (nbr : Fin (6*r) → Fin 13 → Fin r) (x : RouteInput r r w)
    (a : Fin (6*r)) (k : Fin w) :
    (backwardFormula nbr a k).eval x = true ↔
      ∃ p : Fin 13, flag x (a,p) = true ∧ record x (nbr a p) k = true := by
  unfold backwardFormula
  rw [any_eval]
  constructor
  · rintro ⟨f,hf,hv⟩
    obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hf
    exact ⟨p,by simpa [Formula.eval,flag,record] using hv⟩
  · rintro ⟨p,hp,hv⟩
    refine ⟨_,List.mem_ofFn.mpr ⟨p,rfl⟩,?_⟩
    change (flag x (a,p) && record x (nbr a p) k) = true
    rw [hp,hv]
    rfl

theorem backward_cost (nbr : Fin (6*r) → Fin 13 → Fin r) (a : Fin (6*r)) (k : Fin w) :
    (backwardFormula nbr a k).cost ≤ 27 := by
  unfold backwardFormula
  have h := any_cost (List.ofFn fun p : Fin 13 =>
    Formula.and (.var (Fin.castAdd (r*w) (finProdFinEquiv (a,p))))
      (.var (Fin.natAdd ((6*r)*13) (finProdFinEquiv (nbr a p,k))))) 1 (by
        intro f hf
        obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hf
        simp [Formula.cost])
  simpa using h


theorem forward_route_circuit (r w : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) :
    ∃ c : Circuit ((6*r)*13+(6*r)*w) (r*w), c.size ≤ 157*(r*w) ∧
      ∀ (x : RouteInput r (6*r) w) (b : Fin r) (k : Fin w),
        c.eval x (finProdFinEquiv (b,k)) = true ↔
          ∃ e : Port r, nbr e.1 e.2 = b ∧ flag x e = true ∧ record x e.1 k = true := by
  let fs : Fin (r*w) → Formula ((6*r)*13+(6*r)*w) :=
    fun j => forwardFormula nbr (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  obtain ⟨c,hsize,he⟩ := compile_formulas (inputCircuit _) fs
  have hb := formula_sum_le fs 157 (by intro j; exact forward_cost nbr hd _ _)
  refine ⟨c,?_,?_⟩
  · change c.size ≤ 0+_ at hsize
    omega
  · intro x b k
    rw [he,input_eval]
    simp only [fs, Equiv.symm_apply_apply]
    exact forward_eval nbr x b k

theorem backward_route_circuit (r w : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r) :
    ∃ c : Circuit ((6*r)*13+r*w) ((6*r)*w), c.size ≤ 27*((6*r)*w) ∧
      ∀ (x : RouteInput r r w) (a : Fin (6*r)) (k : Fin w),
        c.eval x (finProdFinEquiv (a,k)) = true ↔
          ∃ p : Fin 13, flag x (a,p) = true ∧ record x (nbr a p) k = true := by
  let fs : Fin ((6*r)*w) → Formula ((6*r)*13+r*w) :=
    fun j => backwardFormula nbr (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  obtain ⟨c,hsize,he⟩ := compile_formulas (inputCircuit _) fs
  have hb := formula_sum_le fs 27 (by intro j; exact backward_cost nbr _ _)
  refine ⟨c,?_,?_⟩
  · change c.size ≤ 0+_ at hsize
    omega
  · intro x a k
    rw [he,input_eval]
    simp only [fs, Equiv.symm_apply_apply]
    exact backward_eval nbr x a k
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def row {n w : ℕ} (x : Bits (n*w)) (a : Fin n) : Bits w :=
  fun k => x (finProdFinEquiv (a,k))

def marks {n w : ℕ} (j : Fin w) (x : Bits (n*w)) : Bits n :=
  fun a => row x a j

def markedSet {n w : ℕ} (j : Fin w) (x : Bits (n*w)) : Finset (Fin n) :=
  Finset.univ.filter (fun a => marks j x a)

def Matching {r : ℕ} (nbr : Fin (6*r) → Fin 13 → Fin r)
    (mark : Bits (6*r)) (f : Flags r) : Prop :=
  (∀ a, mark a = true ↔ ∃ p : Fin 13, f (finProdFinEquiv (a,p)) = true) ∧
  (∀ e g : Port r, f (finProdFinEquiv e) = true → f (finProdFinEquiv g) = true →
    (e.1 = g.1 ∨ nbr e.1 e.2 = nbr g.1 g.2) → e = g)

def ForwardRel {r w : ℕ} (nbr : Fin (6*r) → Fin 13 → Fin r)
    (f : Flags r) (x : Bits ((6*r)*w)) (y : Bits (r*w)) : Prop :=
  ∀ b k, row y b k = true ↔ ∃ e : Port r,
    nbr e.1 e.2 = b ∧ f (finProdFinEquiv e) = true ∧ row x e.1 k = true

theorem forward_row {r w : ℕ} {nbr : Fin (6*r) → Fin 13 → Fin r}
    {f : Flags r} {x : Bits ((6*r)*w)} {y : Bits (r*w)} {j : Fin w}
    (hm : Matching nbr (marks j x) f) (hy : ForwardRel nbr f x y)
    (e : Port r) (he : f (finProdFinEquiv e) = true) :
    row y (nbr e.1 e.2) = row x e.1 := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [hy]
  constructor
  · rintro ⟨g,hg,hfg,hx⟩
    have heq := hm.2 g e hfg he (Or.inr hg)
    simpa [heq] using hx
  · intro hx
    exact ⟨e,rfl,he,hx⟩

theorem marked_forward_card {r w : ℕ} {nbr : Fin (6*r) → Fin 13 → Fin r}
    {f : Flags r} {x : Bits ((6*r)*w)} {y : Bits (r*w)} {j : Fin w}
    (hm : Matching nbr (marks j x) f) (hy : ForwardRel nbr f x y) :
    (markedSet j y).card ≤ (markedSet j x).card := by
  classical
  have hex (b : Fin r) (hb : b ∈ markedSet j y) :
      ∃ e : Port r, nbr e.1 e.2 = b ∧ f (finProdFinEquiv e) = true ∧
        e.1 ∈ markedSet j x := by
    obtain ⟨e,he,hf,hx⟩ := (hy b j).mp ((Finset.mem_filter.mp hb).2)
    exact ⟨e,he,hf,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let g (b : Fin r) (hb : b ∈ markedSet j y) := Classical.choose (hex b hb)
  have hg (b : Fin r) (hb : b ∈ markedSet j y) :
      nbr (g b hb).1 (g b hb).2 = b ∧ f (finProdFinEquiv (g b hb)) = true ∧
        (g b hb).1 ∈ markedSet j x := Classical.choose_spec (hex b hb)
  apply Finset.card_le_card_of_injOn (fun b => if hb : b ∈ markedSet j y then (g b hb).1 else ⟨0,by
    by_contra hn
    have hz : r=0 := by omega
    subst r
    exact Fin.elim0 b⟩)
  · intro b hb
    change b ∈ markedSet j y at hb
    simp only [dif_pos hb]
    exact (hg b hb).2.2
  · intro b hb a ha h
    change b ∈ markedSet j y at hb
    change a ∈ markedSet j y at ha
    simp only [dif_pos hb,dif_pos ha] at h
    have hge := hm.2 (g b hb) (g a ha) (hg b hb).2.1 (hg a ha).2.1 (Or.inl h)
    rw [← (hg b hb).1,← (hg a ha).1,hge]

theorem step_circuit (r w : ℕ) (j : Fin w)
    (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) :
    ∃ c : Circuit ((6*r)*w) (((6*r)*13)+r*w),
      c.size ≤ 2520000*r*(Nat.clog 2 (6*r)+2)+157*(r*w) ∧
      ∀ x : Bits ((6*r)*w),
      (∀ S : Finset (Fin (6*r)), (∀ a ∈ S, marks j x a = true) →
        11*S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card) →
      ∃ f : Flags r, ∃ y : Bits (r*w), c.eval x = pairBits f y ∧
        Matching nbr (marks j x) f ∧ ForwardRel nbr f x y := by
  obtain ⟨m,hm,he⟩ := matching_control r nbr hd
  obtain ⟨d,hdsize,hde⟩ := forward_route_circuit r w nbr hd
  let markCircuit := wireCircuit (fun a : Fin (6*r) => finProdFinEquiv (a,j))
  let mc := compose markCircuit m
  let inp := parallel mc (inputCircuit ((6*r)*w))
  let out := compose inp (parallel (wireCircuit (Fin.castAdd ((6*r)*w))) d)
  refine ⟨out,?_,?_⟩
  · have sz : (inputCircuit ((6*r)*w)).size = 0 := rfl
    simp [out,inp,mc,markCircuit,compose_size,sz]
    omega
  · intro x hx
    let f := mc.eval x
    let y := d.eval (pairBits f x)
    have hmc : mc.eval x = m.eval (marks j x) := by
      rw [compose_eval,wire_eval]
      rfl
    have hinput : inp.eval x = pairBits f x := by simp [inp,f,input_eval]
    refine ⟨f,y,?_,?_,?_⟩
    · simp [out,compose_eval,hinput,y,Function.comp_def]
    · rw [show f = m.eval (marks j x) from hmc]
      exact he _ hx
    · intro b k
      change d.eval (pairBits f x) (finProdFinEquiv (b,k)) = true ↔ _
      rw [hde]
      simp [flag,record,row]

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def TransformSpec (n w v z q : ℕ) (j : Fin w)
    (A : Bits z → Bits w → Bits v) (c : Circuit (z+n*w) (n*v)) : Prop :=
  ∀ (ctx : Bits z) (x : Bits (n*w)), (markedSet j x).card ≤ q →
    ∀ a k, row (c.eval (pairBits ctx x)) a k =
      if marks j x a then A ctx (row x a) k else false

theorem lift_sparse (r w v z q : ℕ) (j : Fin w)
    (A : Bits z → Bits w → Bits v)
    (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
      (fun f => nbr f.1 f.2 = y)).card = 78)
    (hexp : ∀ S : Finset (Fin (6*r)), S.card ≤ q →
      11*S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card)
    (c : Circuit (z+r*w) (r*v)) (hc : TransformSpec r w v z q j A c) :
    ∃ d : Circuit (z+(6*r)*w) ((6*r)*v),
      d.size ≤ c.size + (2520000*r*(Nat.clog 2 (6*r)+2)+157*(r*w)+27*((6*r)*v)) ∧
      TransformSpec (6*r) w v z q j A d := by
  obtain ⟨st,hs,he⟩ := step_circuit r w j nbr hd
  obtain ⟨back,hb,hbe⟩ := backward_route_circuit r v nbr
  let L := (6*r)*13
  let R := r*w
  let keep := parallel (wireCircuit (Fin.castAdd ((6*r)*w))) (compose (wireCircuit (Fin.natAdd z)) st)
  -- keep has outputs ctx ++ (flags ++ y)
  let toFlags : Circuit (z+(L+R)) L :=
    wireCircuit (fun a => Fin.natAdd z (Fin.castAdd R a))
  let toCtxY : Circuit (z+(L+R)) (z+R) :=
    wireCircuit (Fin.addCases (Fin.castAdd (L+R)) (fun a => Fin.natAdd z (Fin.natAdd L a)))
  let mid := parallel toFlags (compose toCtxY c)
  let d := compose keep (compose mid back)
  refine ⟨d,?_,?_⟩
  · simp [d,keep,mid,toFlags,toCtxY,compose_size]
    omega
  · intro ctx x hq a k
    have hex : ∀ S : Finset (Fin (6*r)), (∀ b ∈ S, marks j x b = true) →
        11*S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card := by
      intro S hS
      apply hexp
      exact (Finset.card_le_card (show S ⊆ markedSet j x from fun b hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS b hb⟩)).trans hq
    obtain ⟨f,y,hst,hm,hy⟩ := he x hex
    have hkeep : keep.eval (pairBits ctx x) = pairBits ctx (pairBits f y) := by
      simp [keep,compose_eval,Function.comp_def,hst]
    have hf : toFlags.eval (pairBits ctx (pairBits f y)) = f := by
      funext i
      simp [toFlags,Function.comp_def]
    have hcy : toCtxY.eval (pairBits ctx (pairBits f y)) = pairBits ctx y := by
      funext i
      refine Fin.addCases (fun b => ?_) (fun b => ?_) i <;> simp [toCtxY,Function.comp_def,R]
    have hmid : mid.eval (pairBits ctx (pairBits f y)) = pairBits f (c.eval (pairBits ctx y)) := by
      simp [mid,compose_eval,hf,hcy]
    have hres : d.eval (pairBits ctx x) = back.eval (pairBits f (c.eval (pairBits ctx y))) := by
      simp only [d,compose_eval,hkeep,hmid]
    have hcount := (marked_forward_card hm hy).trans hq
    rw [hres]
    apply Bool.eq_iff_iff.mpr
    change back.eval (pairBits f (c.eval (pairBits ctx y))) (finProdFinEquiv (a,k)) = true ↔ _
    rw [hbe]
    simp only [flag,record,pair_left,pair_right]
    by_cases ha : marks j x a = true
    · simp only [ha,if_true]
      obtain ⟨p,hp⟩ := (hm.1 a).mp ha
      have hyrow : row y (nbr a p) = row x a := forward_row hm hy (a,p) hp
      have hmy : marks j y (nbr a p) = true := by
        change row y (nbr a p) j = true
        rw [hyrow]
        exact ha
      have hv : row (c.eval (pairBits ctx y)) (nbr a p) k = A ctx (row x a) k := by
        rw [hc ctx y hcount, hmy,hyrow]; rfl
      constructor
      · rintro ⟨p',hfp',hval⟩
        have hpp := hm.2 (a,p') (a,p) hfp' hp (Or.inl rfl)
        have hpp' : p'=p := congrArg Prod.snd hpp
        subst p'
        exact hv ▸ hval
      · intro hval
        exact ⟨p,hp,by rw [← hv] at hval; exact hval⟩
    · have ha' : marks j x a = false := by cases h : marks j x a <;> simp_all
      simp only [ha',Bool.false_eq_true,if_false,iff_false]
      rintro ⟨p,hp,_⟩
      exact ha ((hm.1 a).mpr ⟨p,hp⟩)
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def ExpanderFamily (K q : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → K*q ≤ 6*r →
    ∃ nbr : Fin (6*r) → Fin 13 → Fin r,
      (∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
        (fun e => nbr e.1 e.2 = y)).card = 78) ∧
      ∀ S : Finset (Fin (6*r)), S.card ≤ q →
        11*S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card

theorem sparse_recursion (K q w v z B : ℕ) (j : Fin w) (A : Bits z → Bits w → Bits v)
    (hexp : ExpanderFamily K q)
    (hbase : ∀ n : ℕ, n ≤ max 1 (K*q) →
      ∃ c : Circuit (z+n*w) (n*v), c.size ≤ B ∧ TransformSpec n w v z q j A c)
    (t : ℕ) :
    ∃ c : Circuit (z+(6^t)*w) ((6^t)*v),
      c.size ≤ B+3000000*(6^t)*(Nat.clog 2 (6^t)+2+w+v) ∧
      TransformSpec (6^t) w v z q j A c := by
  induction t with
  | zero =>
    obtain ⟨c,hc,he⟩ := hbase 1 (by omega)
    exact ⟨c,by simp only [Nat.pow_zero]; omega,he⟩
  | succ t ih =>
    let r := 6^t
    have hr : 1 ≤ r := Nat.pow_pos (by decide)
    have hN : 6^(t+1) = 6*r := by simp [r,Nat.pow_succ,Nat.mul_comm]
    rw [hN]
    by_cases hsmall : 6*r ≤ max 1 (K*q)
    · obtain ⟨c,hc,he⟩ := hbase (6*r) hsmall
      exact ⟨c,by omega,he⟩
    · have hlarge : K*q ≤ 6*r := by omega
      obtain ⟨nbr,hd,hex⟩ := hexp r hr hlarge
      obtain ⟨c,hc,he⟩ := ih
      obtain ⟨d,hdsize,hde⟩ := lift_sparse r w v z q j A nbr hd hex c he
      refine ⟨d,?_,hde⟩
      let L := Nat.clog 2 (6*r)+2+w+v
      have hlog : Nat.clog 2 r ≤ Nat.clog 2 (6*r) := Nat.clog_mono_right _ (by omega)
      change c.size ≤ B+3000000*r*(Nat.clog 2 r+2+w+v) at hc
      have hc' : c.size ≤ B+3000000*r*L := by
        apply hc.trans
        apply Nat.add_le_add_left
        exact Nat.mul_le_mul_left _ (by dsimp [L]; omega)
      have h1 : 2520000*r*(Nat.clog 2 (6*r)+2) ≤ 3000000*r*L :=
        Nat.mul_le_mul (by omega) (by dsimp [L]; omega)
      have h2 : 157*(r*w) ≤ 3000000*r*L := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul (by omega) (by dsimp [L]; omega)
      have h3 : 27*(6*r*v) ≤ 3000000*r*L := by
        rw [← Nat.mul_assoc,← Nat.mul_assoc]
        exact Nat.mul_le_mul (by omega) (by dsimp [L]; omega)
      have h4 : 3000000*(6*r)*L = 6*(3000000*r*L) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm 3000000 6]
      change d.size ≤ B+3000000*(6*r)*L
      omega
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
theorem expander_integral
    (h : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ r : ℕ, 1 ≤ r →
      ∃ nbr : Fin (6*r) → Fin 13 → Fin r,
        (∀ j, (Finset.univ.filter fun p : Fin (6*r) × Fin 13 =>
          nbr p.1 p.2 = j).card = 78) ∧
        ∀ S : Finset (Fin (6*r)), (S.card : ℝ) ≤ δ*(6*r : ℕ) →
          11*S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ q : ℕ, ExpanderFamily K q := by
  obtain ⟨δ,hδ,_,hex⟩ := h
  obtain ⟨K,hK⟩ := exists_nat_gt (1/δ)
  have hKpos : 0 < (K : ℝ) := lt_trans (by positivity) hK
  have hKn : 1 ≤ K := by exact_mod_cast hKpos
  have hKd : 1 ≤ δ*(K:ℝ) := by
    have h' := (div_lt_iff₀ hδ).mp hK
    rw [mul_comm] at h'
    exact h'.le
  refine ⟨K,hKn,?_⟩
  intro q r hr hqr
  obtain ⟨nbr,hd,he⟩ := hex r hr
  refine ⟨nbr,hd,?_⟩
  intro S hS
  apply he
  have hqr' : (K:ℝ)*(q:ℝ) ≤ ((6*r:ℕ):ℝ) := by exact_mod_cast hqr
  have hS' : (S.card:ℝ) ≤ (q:ℝ) := by exact_mod_cast hS
  calc
    (S.card:ℝ) ≤ (q:ℝ) := hS'
    _ = 1*(q:ℝ) := by simp
    _ ≤ (δ*(K:ℝ))*(q:ℝ) := mul_le_mul_of_nonneg_right hKd (by positivity)
    _ = δ*((K:ℝ)*(q:ℝ)) := by rw [mul_assoc]
    _ ≤ δ*((6*r:ℕ):ℝ) := mul_le_mul_of_nonneg_left hqr' hδ.le
end ParityCircuitProof

open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels
theorem solution :
    ∃ K : ℕ, 1 ≤ K ∧
    ∀ (q w v z B : ℕ) (j : Fin w) (A : Qubits z → Qubits w → Qubits v),
      (∀ n : ℕ, n ≤ max 1 (K*q) →
        ∃ c : BoolCircuit (z+n*w) (n*v), c.size ≤ B ∧
          ∀ (ctx : Qubits z) (x : Qubits (n*w)),
            (Finset.univ.filter (fun a : Fin n => x (finProdFinEquiv (a,j)))).card ≤ q →
            ∀ (a : Fin n) (k : Fin v),
              c.eval (Fin.addCases ctx x) (finProdFinEquiv (a,k)) =
                if x (finProdFinEquiv (a,j)) then A ctx (fun l => x (finProdFinEquiv (a,l))) k else false) →
      ∀ t : ℕ, ∃ c : BoolCircuit (z+(6^t)*w) ((6^t)*v),
        c.size ≤ B+3000000*(6^t)*(Nat.clog 2 (6^t)+2+w+v) ∧
        ∀ (ctx : Qubits z) (x : Qubits ((6^t)*w)),
          (Finset.univ.filter (fun a : Fin (6^t) => x (finProdFinEquiv (a,j)))).card ≤ q →
          ∀ (a : Fin (6^t)) (k : Fin v),
            c.eval (Fin.addCases ctx x) (finProdFinEquiv (a,k)) =
              if x (finProdFinEquiv (a,j)) then A ctx (fun l => x (finProdFinEquiv (a,l))) k else false := by
  obtain ⟨K,hK,hex⟩ := ParityCircuitProof.expander_integral SATotalCoeffLB.L15.lossless_expander_exists
  refine ⟨K,hK,?_⟩
  intro q w v z B j A hbase t
  exact ParityCircuitProof.sparse_recursion K q w v z B j A (hex q) hbase t
