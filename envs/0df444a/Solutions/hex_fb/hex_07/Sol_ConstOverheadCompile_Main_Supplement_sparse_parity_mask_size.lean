-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.sparse_parity_mask_size
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T18:30:40.869975+00:00
-- url     : https://prove2.me/submissions/361884bb-3633-4e1e-a890-26fe6ddf62ea

import Mathlib
import Theorems.hex_60.hex_1b.Thm_SATotalCoeffLB_L15_lossless_expander_exists
import Theorems.hex_d5.hex_ec.Thm_AKSSorting_Core_aks_sorting_network_log_depth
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
    (hk : ∀ f ∈ fs, f.cost  ≤  k) :
    (Formula.all fs).cost  ≤  1+(k+1)*fs.length := by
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
    (e : Port r) : (eligible nbr e).cost  ≤  158 := by
  have hl : (edgeNeighbors nbr e).length  ≤  78 := by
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
    (e : Port r) : (pick nbr e).cost  ≤  2240 := by
  have hl : (earlierPorts e.2).length  ≤  13 := by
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
      ∃ c : Circuit (6*r) ((6*r)*13), c.size  ≤  C*r ∧
        ∀ (x : Bits (6*r)) (e : Port r),
          c.eval x (finProdFinEquiv e) = true ↔
            IsEligible nbr x e ∧ ∀ p : Fin 13, p < e.2 → ¬IsEligible nbr x (e.1,p) := by
  refine ⟨174720,?_⟩
  intro r nbr hd
  let fs : Fin ((6*r)*13) → Formula (6*r) := fun j => pick nbr (finProdFinEquiv.symm j)
  obtain ⟨c,hsize,hval⟩ := compile_formulas (inputCircuit (6*r)) fs
  refine ⟨c,?_,?_⟩
  · have sum_le (l : List (Formula (6*r))) (hl : ∀ f ∈ l, f.cost  ≤  2240) :
        (l.map Formula.cost).sum  ≤  2240*l.length := by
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
    change c.size  ≤  0+((List.ofFn fs).map Formula.cost).sum at hsize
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
    (hexp : 11*(activeSet s).card  ≤ 
      ((activeSet s).biUnion fun i => Finset.univ.image (nbr i)).card) :
    2*(activeSet (step nbr s)).card  ≤  (activeSet s).card := by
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
    (stepFormula nbr j).cost  ≤  30000 := by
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
      11*S.card  ≤  (S.biUnion fun i => Finset.univ.image (nbr i)).card)
    (t : ℕ) (ht : 6*r < 2^t) :
    activeSet (run nbr x t) = ∅ := by
  have h : ∀ k : ℕ, 2^k * (activeSet (run nbr x k)).card  ≤  6*r := by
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
      change 2^ (k+1) * (activeSet (step nbr (run nbr x k))).card  ≤  6*r
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hh).trans ih
  apply Finset.card_eq_zero.mp
  by_contra hn
  have hh := Nat.mul_le_mul_left (2^t) (show 1  ≤  (activeSet (run nbr x t)).card by omega)
  simp only [Nat.mul_one] at hh
  exact (not_lt_of_ge (hh.trans (h t))) ht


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

theorem run_circuit (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
      (fun f => nbr f.1 f.2 = y)).card = 78) (t : ℕ) :
    ∃ c : Circuit (6*r) (StateWidth r), c.size  ≤  2520000*r*(t+1) ∧
      ∀ x : Marks r, c.eval x = run nbr x t := by
  induction t with
  | zero =>
    let fs : Fin (StateWidth r) → Formula (6*r) := Fin.addCases Formula.var (fun _ => .lit false)
    obtain ⟨c,hc,he⟩ := compile_formulas (inputCircuit (6*r)) fs
    have hb := formula_sum_le fs 1 (by intro j; refine Fin.addCases (fun a => ?_) (fun b => ?_) j <;> simp [fs,Formula.cost])
    refine ⟨c,?_,?_⟩
    · change c.size  ≤  0+_ at hc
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
    ∃ c : Circuit (6*r) ((6*r)*13), c.size  ≤  2520000*r*(Nat.clog 2 (6*r)+2) ∧
      ∀ x : Marks r,
      (∀ S : Finset (Fin (6*r)), (∀ a ∈ S, x a = true) →
        11*S.card  ≤  (S.biUnion fun i => Finset.univ.image (nbr i)).card) →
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
    (hk : ∀ f ∈ fs, f.cost  ≤  k) :
    (Formula.any fs).cost  ≤  1+(k+1)*fs.length := by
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
    (forwardFormula nbr b k).cost  ≤  157 := by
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
    (backwardFormula nbr a k).cost  ≤  27 := by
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
    ∃ c : Circuit ((6*r)*13+(6*r)*w) (r*w), c.size  ≤  157*(r*w) ∧
      ∀ (x : RouteInput r (6*r) w) (b : Fin r) (k : Fin w),
        c.eval x (finProdFinEquiv (b,k)) = true ↔
          ∃ e : Port r, nbr e.1 e.2 = b ∧ flag x e = true ∧ record x e.1 k = true := by
  let fs : Fin (r*w) → Formula ((6*r)*13+(6*r)*w) :=
    fun j => forwardFormula nbr (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  obtain ⟨c,hsize,he⟩ := compile_formulas (inputCircuit _) fs
  have hb := formula_sum_le fs 157 (by intro j; exact forward_cost nbr hd _ _)
  refine ⟨c,?_,?_⟩
  · change c.size  ≤  0+_ at hsize
    omega
  · intro x b k
    rw [he,input_eval]
    simp only [fs, Equiv.symm_apply_apply]
    exact forward_eval nbr x b k

theorem backward_route_circuit (r w : ℕ) (nbr : Fin (6*r) → Fin 13 → Fin r) :
    ∃ c : Circuit ((6*r)*13+r*w) ((6*r)*w), c.size  ≤  27*((6*r)*w) ∧
      ∀ (x : RouteInput r r w) (a : Fin (6*r)) (k : Fin w),
        c.eval x (finProdFinEquiv (a,k)) = true ↔
          ∃ p : Fin 13, flag x (a,p) = true ∧ record x (nbr a p) k = true := by
  let fs : Fin ((6*r)*w) → Formula ((6*r)*13+r*w) :=
    fun j => backwardFormula nbr (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  obtain ⟨c,hsize,he⟩ := compile_formulas (inputCircuit _) fs
  have hb := formula_sum_le fs 27 (by intro j; exact backward_cost nbr _ _)
  refine ⟨c,?_,?_⟩
  · change c.size  ≤  0+_ at hsize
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
    (markedSet j y).card  ≤  (markedSet j x).card := by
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
      c.size  ≤  2520000*r*(Nat.clog 2 (6*r)+2)+157*(r*w) ∧
      ∀ x : Bits ((6*r)*w),
      (∀ S : Finset (Fin (6*r)), (∀ a ∈ S, marks j x a = true) →
        11*S.card  ≤  (S.biUnion fun i => Finset.univ.image (nbr i)).card) →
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
  ∀ (ctx : Bits z) (x : Bits (n*w)), (markedSet j x).card  ≤  q →
    ∀ a k, row (c.eval (pairBits ctx x)) a k =
      if marks j x a then A ctx (row x a) k else false

theorem lift_sparse (r w v z q : ℕ) (j : Fin w)
    (A : Bits z → Bits w → Bits v)
    (nbr : Fin (6*r) → Fin 13 → Fin r)
    (hd : ∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
      (fun f => nbr f.1 f.2 = y)).card = 78)
    (hexp : ∀ S : Finset (Fin (6*r)), S.card  ≤  q →
      11*S.card  ≤  (S.biUnion fun i => Finset.univ.image (nbr i)).card)
    (c : Circuit (z+r*w) (r*v)) (hc : TransformSpec r w v z q j A c) :
    ∃ d : Circuit (z+(6*r)*w) ((6*r)*v),
      d.size  ≤  c.size + (2520000*r*(Nat.clog 2 (6*r)+2)+157*(r*w)+27*((6*r)*v)) ∧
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
        11*S.card  ≤  (S.biUnion fun i => Finset.univ.image (nbr i)).card := by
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
  ∀ r : ℕ, 1  ≤  r → K*q  ≤  6*r →
    ∃ nbr : Fin (6*r) → Fin 13 → Fin r,
      (∀ y : Fin r, ((Finset.univ : Finset (Port r)).filter
        (fun e => nbr e.1 e.2 = y)).card = 78) ∧
      ∀ S : Finset (Fin (6*r)), S.card  ≤  q →
        11*S.card  ≤  (S.biUnion fun i => Finset.univ.image (nbr i)).card

theorem sparse_recursion (K q w v z B : ℕ) (j : Fin w) (A : Bits z → Bits w → Bits v)
    (hexp : ExpanderFamily K q)
    (hbase : ∀ n : ℕ, n  ≤  max 1 (K*q) →
      ∃ c : Circuit (z+n*w) (n*v), c.size  ≤  B ∧ TransformSpec n w v z q j A c)
    (t : ℕ) :
    ∃ c : Circuit (z+(6^t)*w) ((6^t)*v),
      c.size  ≤  B+3000000*(6^t)*(Nat.clog 2 (6^t)+2+w+v) ∧
      TransformSpec (6^t) w v z q j A c := by
  induction t with
  | zero =>
    obtain ⟨c,hc,he⟩ := hbase 1 (by omega)
    exact ⟨c,by simp only [Nat.pow_zero]; omega,he⟩
  | succ t ih =>
    let r := 6^t
    have hr : 1  ≤  r := Nat.pow_pos (by decide)
    have hN : 6^(t+1) = 6*r := by simp [r,Nat.pow_succ,Nat.mul_comm]
    rw [hN]
    by_cases hsmall : 6*r  ≤  max 1 (K*q)
    · obtain ⟨c,hc,he⟩ := hbase (6*r) hsmall
      exact ⟨c,by omega,he⟩
    · have hlarge : K*q  ≤  6*r := by omega
      obtain ⟨nbr,hd,hex⟩ := hexp r hr hlarge
      obtain ⟨c,hc,he⟩ := ih
      obtain ⟨d,hdsize,hde⟩ := lift_sparse r w v z q j A nbr hd hex c he
      refine ⟨d,?_,hde⟩
      let L := Nat.clog 2 (6*r)+2+w+v
      have hlog : Nat.clog 2 r  ≤  Nat.clog 2 (6*r) := Nat.clog_mono_right _ (by omega)
      change c.size  ≤  B+3000000*r*(Nat.clog 2 r+2+w+v) at hc
      have hc' : c.size  ≤  B+3000000*r*L := by
        apply hc.trans
        apply Nat.add_le_add_left
        exact Nat.mul_le_mul_left _ (by dsimp [L]; omega)
      have h1 : 2520000*r*(Nat.clog 2 (6*r)+2)  ≤  3000000*r*L :=
        Nat.mul_le_mul (by omega) (by dsimp [L]; omega)
      have h2 : 157*(r*w)  ≤  3000000*r*L := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul (by omega) (by dsimp [L]; omega)
      have h3 : 27*(6*r*v)  ≤  3000000*r*L := by
        rw [← Nat.mul_assoc,← Nat.mul_assoc]
        exact Nat.mul_le_mul (by omega) (by dsimp [L]; omega)
      have h4 : 3000000*(6*r)*L = 6*(3000000*r*L) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm 3000000 6]
      change d.size  ≤  B+3000000*(6*r)*L
      omega
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
theorem expander_integral
    (h : ∃ δ : ℝ, 0 < δ ∧ δ  ≤  1 ∧ ∀ r : ℕ, 1  ≤  r →
      ∃ nbr : Fin (6*r) → Fin 13 → Fin r,
        (∀ j, (Finset.univ.filter fun p : Fin (6*r) × Fin 13 =>
          nbr p.1 p.2 = j).card = 78) ∧
        ∀ S : Finset (Fin (6*r)), (S.card : ℝ)  ≤  δ*(6*r : ℕ) →
          11*S.card  ≤  (S.biUnion fun i => Finset.univ.image (nbr i)).card) :
    ∃ K : ℕ, 1  ≤  K ∧ ∀ q : ℕ, ExpanderFamily K q := by
  obtain ⟨δ,hδ,_,hex⟩ := h
  obtain ⟨K,hK⟩ := exists_nat_gt (1/δ)
  have hKpos : 0 < (K : ℝ) := lt_trans (by positivity) hK
  have hKn : 1  ≤  K := by exact_mod_cast hKpos
  have hKd : 1  ≤  δ*(K:ℝ) := by
    have h' := (div_lt_iff₀ hδ).mp hK
    rw [mul_comm] at h'
    exact h'.le
  refine ⟨K,hKn,?_⟩
  intro q r hr hqr
  obtain ⟨nbr,hd,he⟩ := hex r hr
  refine ⟨nbr,hd,?_⟩
  intro S hS
  apply he
  have hqr' : (K:ℝ)*(q:ℝ)  ≤  ((6*r:ℕ):ℝ) := by exact_mod_cast hqr
  have hS' : (S.card:ℝ)  ≤  (q:ℝ) := by exact_mod_cast hS
  calc
    (S.card:ℝ)  ≤  (q:ℝ) := hS'
    _ = 1*(q:ℝ) := by simp
    _  ≤  (δ*(K:ℝ))*(q:ℝ) := mul_le_mul_of_nonneg_right hKd (by positivity)
    _ = δ*((K:ℝ)*(q:ℝ)) := by rw [mul_assoc]
    _  ≤  δ*((6*r:ℕ):ℝ) := mul_le_mul_of_nonneg_left hqr' hδ.le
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
    (lexFormula ps).cost  ≤  12*ps.length+1 := by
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
    lexLE x ps = true ↔ binaryValue x (ps.map Prod.fst)  ≤  binaryValue x (ps.map Prod.snd) := by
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
    cmpBits ks a b x = true ↔ key ks (row x a)  ≤  key ks (row x b) := by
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
    ((List.ofFn (changedFormula (w:=w) a b)).map Formula.cost).sum  ≤  8*w := by
  classical
  rw [show ((List.ofFn (changedFormula (w:=w) a b)).map Formula.cost).sum =
      ∑ j : Fin (n*w), (changedFormula (w:=w) a b j).cost by
        rw [List.map_ofFn,sum_ofFn_nat]; rfl]
  have h (j : Fin (n*w)) : (changedFormula (w:=w) a b j).cost  ≤ 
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
    ∃ c : Circuit (n*w) (n*w), c.size  ≤  12*ks.length+1+8*w ∧
      ∀ x : Bits (n*w), c.eval x = cmpRows ks a b x := by
  let fs : Fin 1 → Formula (n*w) :=
    fun _ => lexFormula (ks.map fun j => (finProdFinEquiv (a,j),finProdFinEquiv (b,j)))
  obtain ⟨d,hd,he⟩ := compile_formulas (inputCircuit (n*w)) fs
  let pre := retainInput d
  obtain ⟨c,hc,hce⟩ := compile_formulas pre (changedFormula a b)
  have hs := changed_cost (w:=w) a b
  have hb := lexFormula_cost (ks.map fun j => (finProdFinEquiv (a,j),finProdFinEquiv (b,j)))
  simp only [List.length_map] at hb
  have hd' : d.size  ≤  12*ks.length+1 := by
    have hi : (inputCircuit (n*w)).size = 0 := rfl
    simp [fs,hi] at hd
    omega
  refine ⟨c,?_,?_⟩
  · change c.size  ≤  d.size + _ at hc
    omega
  · intro x
    funext j
    rw [hce,retain_eval,changed_eval,he,input_eval,cmpRows]
    simp [fs,lexFormula_eval,cmpBits]
    split <;> simp_all

def runComparators {n w : ℕ} (ks : List (Fin w)) (ps : List (Fin n × Fin n)) (x : Bits (n*w)) :
    Bits (n*w) := ps.foldl (fun y p => cmpRows ks p.1 p.2 y) x

theorem runComparators_circuit (n w : ℕ) (ks : List (Fin w)) (ps : List (Fin n × Fin n)) :
    ∃ c : Circuit (n*w) (n*w), c.size  ≤  (12*ks.length+1+8*w)*ps.length ∧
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
    (haks : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2  ≤  n → ∃ N : ComparatorNetwork n,
      (N.depth : ℝ)  ≤  c * Real.logb 2 n ∧
      (N.size : ℝ)  ≤  c * n * Real.logb 2 n ∧ N.Sorts) :
    ∃ K : ℕ, 1  ≤  K ∧ ∀ (n w : ℕ) (ks : List (Fin w)),
      ∃ c : Circuit (n*w) (n*w),
        c.size  ≤  K*(12*ks.length+1+8*w)*n*(Nat.clog 2 n) ∧
        ∀ x : Bits (n*w),
          Monotone (keyRows ks (c.eval x)) ∧
          ∃ e : Equiv.Perm (Fin n), ∀ a, row (c.eval x) a = row x (e a) := by
  obtain ⟨C,hC,haks⟩ := haks
  obtain ⟨K,hK⟩ := exists_nat_gt C
  refine ⟨K,by exact_mod_cast lt_trans hC hK,?_⟩
  intro n w ks
  by_cases hn : 2  ≤  n
  · obtain ⟨N,_,hs,hN⟩ := haks n hn
    obtain ⟨c,hc,he⟩ := runComparators_circuit n w ks N.layers.flatten
    have hlog : Real.logb 2 (n:ℝ)  ≤  (Nat.clog 2 n : ℝ) := by
      rw [← Real.natCeil_logb_natCast 2 n]
      exact Nat.le_ceil _
    have hg : (N.size : ℝ)  ≤  (K:ℝ)*(n:ℝ)*(Nat.clog 2 n : ℝ) := calc
      _  ≤  C * n * Real.logb 2 n := hs
      _  ≤  C*n*(Nat.clog 2 n : ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _  ≤  (K:ℝ)*n*(Nat.clog 2 n : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK.le (by positivity)) (by positivity)
    have hg' : N.size  ≤  K*n*Nat.clog 2 n := by exact_mod_cast hg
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

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def boolOp {n : ℕ} (op : Bool → Bool → Bool) (a b : Fin n) : Formula n :=
  .or
    (.and (.var a) (.or (.and (.var b) (.lit (op true true))) (.and (.neg (.var b)) (.lit (op true false)))))
    (.and (.neg (.var a)) (.or (.and (.var b) (.lit (op false true))) (.and (.neg (.var b)) (.lit (op false false)))))

theorem boolOp_eval {n : ℕ} (op : Bool → Bool → Bool) (x : Bits n) (a b : Fin n) :
    (boolOp op a b).eval x = op (x a) (x b) := by
  cases ha : x a <;> cases hb : x b <;> simp [boolOp,Formula.eval,ha,hb]

theorem boolOp_cost {n : ℕ} (op : Bool → Bool → Bool) (a b : Fin n) :
    (boolOp op a b).cost = 16 := by rfl

def eqKeyFormula {n k v : ℕ} (ks : List (Fin k)) (a b : Fin n) : Formula (n*k+n*v) :=
  Formula.all (ks.map fun j => equalFormula
    (Fin.castAdd (n*v) (finProdFinEquiv (a,j))) (Fin.castAdd (n*v) (finProdFinEquiv (b,j))))

theorem eqKeyFormula_eval {n k v : ℕ} (ks : List (Fin k)) (a b : Fin n)
    (keys : Bits (n*k)) (vals : Bits (n*v)) :
    (eqKeyFormula (v:=v) ks a b).eval (pairBits keys vals) = true ↔
      ∀ j ∈ ks, row keys a j = row keys b j := by
  unfold eqKeyFormula
  rw [all_eval]
  simp [equalFormula_eval,row]

theorem eqKeyFormula_cost {n k v : ℕ} (ks : List (Fin k)) (a b : Fin n) :
    (eqKeyFormula (v:=v) ks a b).cost  ≤  1+6*ks.length := by
  unfold eqKeyFormula
  have h := all_cost (ks.map fun j => equalFormula
    (Fin.castAdd (n*v) (finProdFinEquiv (a,j))) (Fin.castAdd (n*v) (finProdFinEquiv (b,j)))) 5 (by
      intro f hf
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
      rfl)
  simpa using h

def updatePayload {n v : ℕ} (op : Bool → Bool → Bool) (a b : Fin n)
    (c : Bool) (vals : Bits (n*v)) : Bits (n*v) :=
  fun j => let p := finProdFinEquiv.symm j
    if p.1 = a ∧ c = true then op (row vals a p.2) (row vals b p.2) else vals j

def updateFormula {n k v : ℕ} (op : Bool → Bool → Bool) (a b : Fin n)
    (j : Fin (n*k+n*v)) : Formula ((n*k+n*v)+1) :=
  Fin.addCases
    (fun i => Formula.var (Fin.castAdd 1 (Fin.castAdd (n*v) i)))
    (fun i =>
      let p := finProdFinEquiv.symm i
      let u := Fin.castAdd 1 (Fin.natAdd (n*k) i)
      let t := Fin.castAdd 1 (Fin.natAdd (n*k) (finProdFinEquiv (b,p.2)))
      let c := Fin.natAdd (n*k+n*v) (0 : Fin 1)
      if p.1 = a then
        .or (.and (.var c) (boolOp op u t)) (.and (.neg (.var c)) (.var u))
      else .var u) j

theorem updateFormula_eval {n k v : ℕ} (op : Bool → Bool → Bool) (a b : Fin n)
    (keys : Bits (n*k)) (vals : Bits (n*v)) (c : Bits 1) (j : Fin (n*k+n*v)) :
    (updateFormula op a b j).eval (pairBits (pairBits keys vals) c) =
      pairBits keys (updatePayload op a b (c 0) vals) j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [updateFormula,Formula.eval]
  · obtain ⟨⟨u,l⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin v ≃ Fin (n*v)).surjective i
    simp only [updateFormula,Fin.addCases_right,Equiv.symm_apply_apply,pair_right,updatePayload]
    by_cases h : u = a
    · subst u
      simp only [if_pos rfl,Formula.eval,boolOp_eval,pair_left,pair_right,true_and]
      cases hc : c 0 <;> simp [hc,row,Formula.eval,boolOp_eval]
    · simp [h,Formula.eval]

theorem updateFormula_cost {n k v : ℕ} (op : Bool → Bool → Bool) (a b : Fin n) :
    ((List.ofFn (updateFormula (k:=k) (v:=v) op a b)).map Formula.cost).sum  ≤  20*v := by
  rw [List.map_ofFn,sum_ofFn_nat]
  rw [Fin.sum_univ_add]
  simp only [Function.comp_def,updateFormula,Fin.addCases_left,Fin.addCases_right,Formula.cost]
  simp only [Finset.sum_const_zero,Nat.zero_add]
  have h (j : Fin (n*v)) : (if (finProdFinEquiv.symm j).1 = a then
      Formula.or (Formula.and (Formula.var (Fin.natAdd (n*k+n*v) (0:Fin 1)))
        (boolOp op (Fin.castAdd 1 (Fin.natAdd (n*k) j))
          (Fin.castAdd 1 (Fin.natAdd (n*k) (finProdFinEquiv (b,(finProdFinEquiv.symm j).2))))))
        (Formula.and (Formula.neg (Formula.var (Fin.natAdd (n*k+n*v) (0:Fin 1))))
          (Formula.var (Fin.castAdd 1 (Fin.natAdd (n*k) j))))
      else Formula.var (Fin.castAdd 1 (Fin.natAdd (n*k) j))).cost =
        if (finProdFinEquiv.symm j).1 = a then 20 else 0 := by
    split <;> simp_all [Formula.cost,boolOp_cost]
  simp_rw [h]
  have hEq := Equiv.sum_comp (finProdFinEquiv : Fin n × Fin v ≃ Fin (n*v))
    (fun j => if (finProdFinEquiv.symm j).1 = a then (20:ℕ) else 0)
  rw [← hEq]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have he (i : Fin n) : (∑ j : Fin v, if i = a then (20:ℕ) else 0) = (if i = a then 20*v else 0) := by
    by_cases hi : i = a <;> simp [hi,Nat.mul_comm]
  simp_rw [he]
  simp

theorem adjacent_update_circuit (n k v : ℕ) (ks : List (Fin k)) (op : Bool → Bool → Bool) (a b : Fin n) :
    ∃ c : Circuit (n*k+n*v) (n*k+n*v), c.size  ≤  1+6*ks.length+20*v ∧
      ∀ (keys : Bits (n*k)) (vals : Bits (n*v)),
        c.eval (pairBits keys vals) =
          pairBits keys (updatePayload op a b (decide (∀ j ∈ ks, row keys a j = row keys b j)) vals) := by
  classical
  let fs : Fin 1 → Formula (n*k+n*v) := fun _ => eqKeyFormula ks a b
  obtain ⟨d,hd,he⟩ := compile_formulas (inputCircuit (n*k+n*v)) fs
  let pre := retainInput d
  obtain ⟨c,hc,hce⟩ := compile_formulas pre (updateFormula op a b)
  have hs := updateFormula_cost (k:=k) (v:=v) op a b
  have hb := eqKeyFormula_cost (v:=v) ks a b
  have hd' : d.size  ≤  1+6*ks.length := by
    have hi : (inputCircuit (n*k+n*v)).size = 0 := rfl
    simp [fs,hi] at hd
    omega
  refine ⟨c,?_,?_⟩
  · change c.size  ≤  d.size + _ at hc
    omega
  · intro keys vals
    funext j
    rw [hce,retain_eval,updateFormula_eval,he,input_eval]
    have h : (eqKeyFormula (v:=v) ks a b).eval (pairBits keys vals) =
        decide (∀ j ∈ ks, row keys a j = row keys b j) := by
      apply Bool.eq_iff_iff.mpr
      rw [eqKeyFormula_eval]
      simp
    rw [show fs 0 = eqKeyFormula (v:=v) ks a b from rfl,h]
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

theorem binaryValue_eq_iff {k : ℕ} (x y : Bits k) (ks : List (Fin k)) :
    binaryValue x ks = binaryValue y ks ↔ ∀ a ∈ ks, x a = y a := by
  induction ks with
  | nil => simp [binaryValue]
  | cons a ks ih =>
    have h1 := binaryValue_lt x ks
    have h2 := binaryValue_lt y ks
    simp only [binaryValue,List.mem_cons,forall_eq_or_imp]
    cases hx : x a <;> cases hy : y a <;> simp [hx,hy,← ih] <;> omega

theorem keyEq_iff {n k : ℕ} (ks : List (Fin k)) (keys : Bits (n*k)) (a b : Fin n) :
    (∀ j ∈ ks, row keys a j = row keys b j) ↔ keyRows ks keys a = keyRows ks keys b := by
  exact (binaryValue_eq_iff _ _ _).symm

def updateByKey {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool) (a b : Fin n)
    (keys : Bits (n*k)) (vals : Bits (n*v)) : Bits (n*v) :=
  updatePayload op a b (decide (keyRows ks keys a = keyRows ks keys b)) vals

theorem update_row {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool) (a b i : Fin n)
    (keys : Bits (n*k)) (vals : Bits (n*v)) (j : Fin v) :
    row (updateByKey ks op a b keys vals) i j =
      if i = a ∧ keyRows ks keys a = keyRows ks keys b then op (row vals a j) (row vals b j)
      else row vals i j := by
  simp only [row,updateByKey,updatePayload,Equiv.symm_apply_apply,decide_eq_true_eq]

-- Forward steps (i,i-1), in increasing order i=1,...,n-1.
def forwardSteps (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun i => if hi : 0 < i.val then
      some (i,⟨i.val-1,by omega⟩) else none

def backwardSteps (n : ℕ) : List (Fin n × Fin n) :=
  ((forwardSteps n).map fun p => (p.2,p.1)).reverse

def runUpdates {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool)
    (ps : List (Fin n × Fin n)) (keys : Bits (n*k)) (vals : Bits (n*v)) : Bits (n*v) :=
  ps.foldl (fun y p => updateByKey ks op p.1 p.2 keys y) vals

theorem updates_circuit (n k v : ℕ) (ks : List (Fin k)) (op : Bool → Bool → Bool)
    (ps : List (Fin n × Fin n)) :
    ∃ c : Circuit (n*k+n*v) (n*k+n*v), c.size  ≤  (1+6*ks.length+20*v)*ps.length ∧
      ∀ (keys : Bits (n*k)) (vals : Bits (n*v)),
        c.eval (pairBits keys vals) = pairBits keys (runUpdates ks op ps keys vals) := by
  induction ps with
  | nil => exact ⟨inputCircuit _,by rfl,fun keys vals => input_eval _ _⟩
  | cons p ps ih =>
    obtain ⟨d,hd,he⟩ := adjacent_update_circuit n k v ks op p.1 p.2
    obtain ⟨c,hc,hce⟩ := ih
    refine ⟨compose d c,?_,?_⟩
    · rw [compose_size,List.length_cons,Nat.mul_succ]
      omega
    · intro keys vals
      rw [compose_eval,he,hce]
      simp [runUpdates,updateByKey,keyEq_iff]

-- A version indexed by a natural prefix length, making the scan invariant transparent.
def prefixRun {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool)
    (keys : Bits (n*k)) (vals : Bits (n*v)) : ℕ → Bits (n*v)
  | 0 => vals
  | t+1 =>
      if ht : t+1 < n then
        updateByKey ks op ⟨t+1,ht⟩ ⟨t,by omega⟩ keys (prefixRun ks op keys vals t)
      else prefixRun ks op keys vals t

def prefixSet {n : ℕ} (keys : Fin n → ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun a => a  ≤  i ∧ keys a = keys i

theorem prefixSet_succ_eq {n : ℕ} (keys : Fin n → ℕ) (i j : Fin n)
    (hij : j.val = i.val+1) (h : keys i = keys j) :
    prefixSet keys j = insert j (prefixSet keys i) := by
  ext a
  simp only [prefixSet,mem_filter,mem_univ,true_and,mem_insert]
  change (a.val  ≤  j.val ∧ keys a = keys j) ↔ a=j ∨ a.val  ≤  i.val ∧ keys a = keys i
  rw [h]
  constructor
  · rintro ⟨ha,hk⟩
    by_cases he : a=j
    · exact Or.inl he
    · right
      refine ⟨?_,hk⟩
      have hn : a.val ≠ j.val := fun hh => he (Fin.ext hh)
      omega
  · rintro (rfl|⟨ha,hk⟩)
    · simp
    · exact ⟨by omega,hk⟩

theorem prefixSet_succ_ne {n : ℕ} (keys : Fin n → ℕ) (hm : Monotone keys)
    (i j : Fin n) (hij : j.val = i.val+1) (h : keys i ≠ keys j) :
    prefixSet keys j = {j} := by
  ext a
  simp only [prefixSet,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨ha,hk⟩
    by_contra hne
    have hn : a.val ≠ j.val := fun hh => hne (Fin.ext hh)
    have hai : a  ≤  i := by change a.val  ≤  i.val; change a.val  ≤  j.val at ha; omega
    have hij' : i  ≤  j := by change i.val  ≤  j.val; omega
    exact h (Nat.le_antisymm (hm hij') (hk ▸ hm hai))
  · rintro rfl; simp

theorem prefixSet_zero {n : ℕ} (keys : Fin n → ℕ) (i : Fin n) (hi : i.val=0) :
    prefixSet keys i = {i} := by
  ext a
  simp only [prefixSet,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨ha,_⟩
    apply Fin.ext
    change a.val  ≤  i.val at ha
    omega
  · rintro rfl; simp

theorem prefixRun_spec {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op] (hid : ∀ b, op b false = b)
    (keys : Bits (n*k)) (vals : Bits (n*v)) (hm : Monotone (keyRows ks keys))
    (t : ℕ) :
    ∀ (i : Fin n) (j : Fin v), row (prefixRun ks op keys vals t) i j =
      if i.val  ≤  t then (prefixSet (keyRows ks keys) i).fold op false (fun a => row vals a j)
      else row vals i j := by
  induction t with
  | zero =>
    intro i j
    by_cases hi : i.val=0
    · rw [prefixRun,if_pos (by omega),prefixSet_zero _ i hi]
      simp [hid]
    · rw [prefixRun,if_neg (by omega)]
  | succ t ih =>
    intro i j
    by_cases ht : t+1<n
    · let a : Fin n := ⟨t+1,ht⟩
      let b : Fin n := ⟨t,by omega⟩
      rw [prefixRun,dif_pos ht,update_row]
      by_cases hi : i=a
      · subst i
        change (if a=a ∧ keyRows ks keys a = keyRows ks keys b then _ else _) = _
        have ha1 : a.val  ≤  t+1 := by simp [a]
        by_cases heq : keyRows ks keys a = keyRows ks keys b
        · rw [if_pos ⟨rfl,heq⟩, if_pos ha1, ih a j, ih b j]
          have ha : ¬(a.val ≤ t) := by dsimp [a]; omega
          have hb : b.val ≤ t := by simp [b]
          rw [if_neg ha,if_pos hb,prefixSet_succ_eq _ b a rfl heq.symm]
          rw [Finset.fold_insert]
          intro hmem
          have hh := (Finset.mem_filter.mp hmem).2.1
          change a.val  ≤  b.val at hh
          dsimp [a,b] at hh
          omega
        · rw [if_neg (by intro h; exact heq h.2),if_pos ha1,ih a j]
          have ha : ¬(a.val ≤ t) := by dsimp [a]; omega
          rw [if_neg ha,prefixSet_succ_ne _ hm b a rfl (Ne.symm heq)]
          simp [hid]
      · rw [if_neg (by intro h; exact hi h.1),ih i j]
        have hh : i.val ≠ t+1 := fun h => hi (Fin.ext h)
        by_cases hi' : i.val  ≤  t
        · simp [hi',show i.val ≤ t+1 by omega]
        · simp [hi',show ¬(i.val ≤ t+1) by omega]
    · rw [prefixRun,dif_neg ht,ih i j]
      have hlt := i.isLt
      simp [show i.val ≤ t by omega,show i.val ≤ t+1 by omega]


def groupSet {n : ℕ} (keys : Fin n → ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun a => keys a = keys i

theorem group_eq_prefix_last {n : ℕ} (keys : Fin n → ℕ) (i : Fin n) (hi : i.val+1=n) :
    groupSet keys i = prefixSet keys i := by
  ext a
  simp only [groupSet,prefixSet,mem_filter,mem_univ,true_and]
  have ha := a.isLt
  have hle : a  ≤  i := by change a.val  ≤  i.val; omega
  simp [hle]

theorem group_eq_prefix_ne {n : ℕ} (keys : Fin n → ℕ) (hm : Monotone keys)
    (i j : Fin n) (hij : j.val = i.val+1) (hne : keys i ≠ keys j) :
    groupSet keys i = prefixSet keys i := by
  ext a
  simp only [groupSet,prefixSet,mem_filter,mem_univ,true_and]
  constructor
  · intro ha
    refine ⟨?_,ha⟩
    by_contra hn
    have hji : i  ≤  j := by change i.val  ≤  j.val; omega
    have hja : j  ≤  a := by change j.val  ≤  a.val; change ¬(a.val ≤ i.val) at hn; omega
    exact hne (Nat.le_antisymm (hm hji) (ha ▸ hm hja))
  · exact And.right

def suffixRun {n k v : ℕ} (ks : List (Fin k)) (keys : Bits (n*k)) (pref : Bits (n*v)) :
    ℕ → Bits (n*v)
  | 0 => pref
  | t+1 =>
    if ht : t+1<n then
      updateByKey ks (fun _ b => b) ⟨n-2-t,by omega⟩ ⟨n-1-t,by omega⟩ keys
        (suffixRun ks keys pref t)
    else suffixRun ks keys pref t

theorem suffixRun_spec {n k v : ℕ} (ks : List (Fin k)) (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op]
    (keys : Bits (n*k)) (vals pref : Bits (n*v)) (hm : Monotone (keyRows ks keys))
    (hpref : ∀ i j, row pref i j =
      (prefixSet (keyRows ks keys) i).fold op false (fun a => row vals a j)) (t : ℕ) :
    ∀ (i : Fin n) (j : Fin v), row (suffixRun ks keys pref t) i j =
      if n-1-i.val ≤ t then (groupSet (keyRows ks keys) i).fold op false (fun a => row vals a j)
      else row pref i j := by
  induction t with
  | zero =>
    intro i j
    rw [suffixRun]
    by_cases hi : n-1-i.val ≤ 0
    · rw [if_pos hi,hpref,group_eq_prefix_last _ i (by have := i.isLt; omega)]
    · rw [if_neg hi]
  | succ t ih =>
    intro i j
    by_cases ht : t+1<n
    · let a : Fin n := ⟨n-2-t,by omega⟩
      let b : Fin n := ⟨n-1-t,by omega⟩
      rw [suffixRun,dif_pos ht,update_row]
      by_cases hi : i=a
      · subst i
        change (if a=a ∧ keyRows ks keys a = keyRows ks keys b then _ else _) = _
        have ha1 : n-1-a.val ≤ t+1 := by dsimp [a]; omega
        have ha : ¬(n-1-a.val ≤ t) := by dsimp [a]; omega
        have hb : n-1-b.val ≤ t := by dsimp [b]; omega
        by_cases heq : keyRows ks keys a = keyRows ks keys b
        · rw [if_pos ⟨rfl,heq⟩,if_pos ha1]
          change row (suffixRun ks keys pref t) b j = _
          rw [ih b j,if_pos hb]
          have hset : groupSet (keyRows ks keys) b = groupSet (keyRows ks keys) a := by
            simp [groupSet,heq]
          rw [hset]
        · rw [if_neg (by intro h; exact heq h.2),if_pos ha1,ih a j,if_neg ha,hpref]
          rw [group_eq_prefix_ne _ hm a b (by dsimp [a,b]; omega) heq]
      · rw [if_neg (by intro h; exact hi h.1),ih i j]
        have hh : i.val ≠ n-2-t := fun h => hi (Fin.ext h)
        by_cases hi' : n-1-i.val ≤ t
        · simp [hi',show n-1-i.val ≤ t+1 by omega]
        · simp [hi',show ¬(n-1-i.val ≤ t+1) by omega]
    · rw [suffixRun,dif_neg ht,ih i j]
      have hlt := i.isLt
      simp [show n-1-i.val ≤ t by omega,show n-1-i.val ≤ t+1 by omega]

theorem prefix_circuit (n k v : ℕ) (ks : List (Fin k)) (op : Bool → Bool → Bool) (t : ℕ) :
    ∃ c : Circuit (n*k+n*v) (n*k+n*v), c.size  ≤  (1+6*ks.length+20*v)*t ∧
      ∀ keys vals, c.eval (pairBits keys vals) = pairBits keys (prefixRun ks op keys vals t) := by
  induction t with
  | zero => exact ⟨inputCircuit _,by rfl,fun keys vals => input_eval _ _⟩
  | succ t ih =>
    obtain ⟨c,hc,he⟩ := ih
    by_cases ht : t+1<n
    · obtain ⟨d,hd,hde⟩ := adjacent_update_circuit n k v ks op ⟨t+1,ht⟩ ⟨t,by omega⟩
      refine ⟨compose c d,?_,?_⟩
      · rw [compose_size,Nat.mul_succ]; omega
      · intro keys vals
        rw [compose_eval,he,hde,prefixRun,dif_pos ht]
        simp [updateByKey,keyEq_iff]
    · refine ⟨c,?_,?_⟩
      · rw [Nat.mul_succ]; omega
      · intro keys vals
        rw [he,prefixRun,dif_neg ht]

theorem suffix_circuit (n k v : ℕ) (ks : List (Fin k)) (t : ℕ) :
    ∃ c : Circuit (n*k+n*v) (n*k+n*v), c.size  ≤  (1+6*ks.length+20*v)*t ∧
      ∀ keys vals, c.eval (pairBits keys vals) = pairBits keys (suffixRun ks keys vals t) := by
  induction t with
  | zero => exact ⟨inputCircuit _,by rfl,fun keys vals => input_eval _ _⟩
  | succ t ih =>
    obtain ⟨c,hc,he⟩ := ih
    by_cases ht : t+1<n
    · obtain ⟨d,hd,hde⟩ := adjacent_update_circuit n k v ks (fun _ b => b)
        ⟨n-2-t,by omega⟩ ⟨n-1-t,by omega⟩
      refine ⟨compose c d,?_,?_⟩
      · rw [compose_size,Nat.mul_succ]; omega
      · intro keys vals
        rw [compose_eval,he,hde,suffixRun,dif_pos ht]
        simp [updateByKey,keyEq_iff]
    · refine ⟨c,?_,?_⟩
      · rw [Nat.mul_succ]; omega
      · intro keys vals
        rw [he,suffixRun,dif_neg ht]

theorem segment_aggregate (n k v : ℕ) (ks : List (Fin k)) (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op] (hid : ∀ b, op b false = b) :
    ∃ c : Circuit (n*k+n*v) (n*v), c.size  ≤  2*(1+6*ks.length+20*v)*n ∧
      ∀ (keys : Bits (n*k)) (vals : Bits (n*v)), Monotone (keyRows ks keys) →
        ∀ i j, row (c.eval (pairBits keys vals)) i j =
          (groupSet (keyRows ks keys) i).fold op false (fun a => row vals a j) := by
  obtain ⟨p,hp,hpe⟩ := prefix_circuit n k v ks op n
  obtain ⟨s,hs,hse⟩ := suffix_circuit n k v ks n
  let c := compose p (compose s (wireCircuit (Fin.natAdd (n*k))))
  refine ⟨c,?_,?_⟩
  · simp [c,compose_size,Nat.mul_assoc]; omega
  · intro keys vals hm i j
    let pref := prefixRun ks op keys vals n
    have hpre (a : Fin n) (b : Fin v) :
        row pref a b = (prefixSet (keyRows ks keys) a).fold op false (fun a => row vals a b) := by
      have h := prefixRun_spec ks op hid keys vals hm n a b
      rw [if_pos (by have := a.isLt; omega)] at h
      exact h
    have hce : c.eval (pairBits keys vals) = suffixRun ks keys pref n := by
      simp [c,compose_eval,hpe,hse,pref,Function.comp_def]
    rw [hce,suffixRun_spec ks op keys vals pref hm hpre n i j,if_pos (by omega)]
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def allKeys (n : ℕ) : List (Fin n) := List.ofFn id

theorem allKeys_length (n : ℕ) : (allKeys n).length = n := by simp [allKeys]

def bitNat {n : ℕ} (b : Bits n) : ℕ := ∑ i : Fin n, if b i then 2^(n-1-i.val) else 0

theorem binaryValue_all {n : ℕ} (x : Bits n) : binaryValue x (allKeys n) = bitNat x := by
  induction n with
  | zero => simp [allKeys,binaryValue,bitNat]
  | succ n ih =>
    unfold allKeys
    rw [List.ofFn_succ]
    simp only [id_eq,binaryValue,List.length_ofFn]
    have h : binaryValue x (List.ofFn Fin.succ) = binaryValue (fun i : Fin n => x i.succ) (allKeys n) := by
      have hm : List.ofFn (Fin.succ : Fin n → Fin (n+1)) = (allKeys n).map Fin.succ := by
        simp [allKeys,List.map_ofFn,Function.comp_def]
      rw [hm]
      induction allKeys n with
      | nil => rfl
      | cons a as ih => simp [binaryValue,ih]
    rw [h,ih]
    unfold bitNat
    rw [Fin.sum_univ_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ]
    have h : n - 1 - i.val = n+1-1-(i.val+1) := by omega
    rw [h]

theorem key_all {n : ℕ} (x : Bits n) : key (allKeys n) x = bitNat x := binaryValue_all x

-- A width-limited encoding, whose exact numeric value is recovered by the key.
def encode : (n : ℕ) → ℕ → Bits n
  | 0, _ => Fin.elim0
  | n+1, k => Fin.cases (decide (2^n  ≤  k)) (encode n (if 2^n  ≤  k then k-2^n else k))

theorem bitNat_encode (n k : ℕ) (h : k < 2^n) : bitNat (encode n k) = k := by
  induction n generalizing k with
  | zero =>
    have hk : k=0 := by simpa using h
    simp [bitNat,hk]
  | succ n ih =>
    unfold bitNat
    rw [Fin.sum_univ_succ]
    simp only [encode,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,decide_eq_true_eq,Nat.add_sub_cancel,Nat.sub_zero]
    have h' (u : ℕ) : (∑ i : Fin n, if encode n u i then 2^(n-i.succ.val) else 0) = bitNat (encode n u) := by
      unfold bitNat
      apply Finset.sum_congr rfl
      intro i _
      have hi : n-i.succ.val = n-1-i.val := by simp only [Fin.val_succ]; omega
      rw [hi]
    rw [h']
    rw [pow_succ] at h
    by_cases hk : 2^n  ≤  k
    · simp only [hk,if_true]
      rw [ih _ (by omega)]
      omega
    · simp only [hk,if_false,Nat.zero_add]
      exact ih _ (by omega)

theorem key_encode (n k : ℕ) (h : k<2^n) : key (allKeys n) (encode n k) = k := by
  rw [key_all,bitNat_encode _ _ h]

theorem key_injective_all {n : ℕ} : Function.Injective (key (allKeys n)) := by
  intro x y h
  have hh := (binaryValue_eq_iff x y (allKeys n)).mp h
  funext i
  exact hh i (by simp [allKeys,List.mem_ofFn])

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def flattenRows {n w : ℕ} (x : Fin n → Bits w) : Bits (n*w) :=
  fun j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

@[simp] theorem row_flatten {n w : ℕ} (x : Fin n → Bits w) (a : Fin n) :
    row (flattenRows x) a = x a := by
  funext i
  simp only [row,flattenRows,Equiv.symm_apply_apply]

@[simp] theorem flatten_row {n w : ℕ} (x : Bits (n*w)) : flattenRows (row x) = x := by
  funext i
  obtain ⟨⟨a,j⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin w ≃ Fin (n*w)).surjective i
  simp only [row,flattenRows,Equiv.symm_apply_apply]

def leftRows {n k v : ℕ} (x : Bits (n*(k+v))) : Bits (n*k) :=
  flattenRows (fun a i => row x a (Fin.castAdd v i))

def rightRows {n k v : ℕ} (x : Bits (n*(k+v))) : Bits (n*v) :=
  flattenRows (fun a i => row x a (Fin.natAdd k i))

def joinRows {n k v : ℕ} (x : Bits (n*k)) (y : Bits (n*v)) : Bits (n*(k+v)) :=
  flattenRows (fun a => pairBits (row x a) (row y a))

@[simp] theorem left_join {n k v : ℕ} (x : Bits (n*k)) (y : Bits (n*v)) :
    leftRows (joinRows x y) = x := by
  simp [leftRows,joinRows]
@[simp] theorem right_join {n k v : ℕ} (x : Bits (n*k)) (y : Bits (n*v)) :
    rightRows (joinRows x y) = y := by
  simp [rightRows,joinRows]

def leftRowsCircuit (n k v : ℕ) : Circuit (n*(k+v)) (n*k) :=
  wireCircuit (fun j => let p := finProdFinEquiv.symm j
    finProdFinEquiv (p.1,Fin.castAdd v p.2))
def rightRowsCircuit (n k v : ℕ) : Circuit (n*(k+v)) (n*v) :=
  wireCircuit (fun j => let p := finProdFinEquiv.symm j
    finProdFinEquiv (p.1,Fin.natAdd k p.2))
def joinRowsCircuit (n k v : ℕ) : Circuit (n*k+n*v) (n*(k+v)) :=
  wireCircuit (fun j =>
    let p := finProdFinEquiv.symm j
    Fin.addCases (fun i => Fin.castAdd (n*v) (finProdFinEquiv (p.1,i)))
      (fun i => Fin.natAdd (n*k) (finProdFinEquiv (p.1,i))) p.2)

@[simp] theorem leftRows_size (n k v : ℕ) : (leftRowsCircuit n k v).size = 0 := rfl
@[simp] theorem rightRows_size (n k v : ℕ) : (rightRowsCircuit n k v).size = 0 := rfl
@[simp] theorem joinRows_size (n k v : ℕ) : (joinRowsCircuit n k v).size = 0 := rfl
@[simp] theorem leftRows_eval {n k v : ℕ} (x : Bits (n*(k+v))) :
    (leftRowsCircuit n k v).eval x = leftRows x := by
  rw [leftRowsCircuit,wire_eval]; rfl
@[simp] theorem rightRows_eval {n k v : ℕ} (x : Bits (n*(k+v))) :
    (rightRowsCircuit n k v).eval x = rightRows x := by
  rw [rightRowsCircuit,wire_eval]; rfl
@[simp] theorem joinRows_eval {n k v : ℕ} (x : Bits (n*k)) (y : Bits (n*v)) :
    (joinRowsCircuit n k v).eval (pairBits x y) = joinRows x y := by
  funext i
  obtain ⟨⟨a,j⟩,rfl⟩ := (finProdFinEquiv : Fin n × Fin (k+v) ≃ Fin (n*(k+v))).surjective i
  simp only [joinRowsCircuit,wire_eval,Function.comp_def,Equiv.symm_apply_apply,joinRows,flattenRows]
  refine Fin.addCases (fun p => ?_) (fun p => ?_) j <;> simp [row]

theorem key_map {a b : ℕ} (x : Bits b) (f : Fin a → Fin b) (ks : List (Fin a)) :
    key (ks.map f) x = key ks (x ∘ f) := by
  unfold key
  induction ks with
  | nil => rfl
  | cons i is ih => simp [binaryValue,ih,Function.comp_def]

def keysLeft (k v : ℕ) : List (Fin (k+v)) := (allKeys k).map (Fin.castAdd v)
def keysRight (k v : ℕ) : List (Fin (k+v)) := (allKeys v).map (Fin.natAdd k)
@[simp] theorem keysLeft_length (k v : ℕ) : (keysLeft k v).length = k := by simp [keysLeft,allKeys]
@[simp] theorem keysRight_length (k v : ℕ) : (keysRight k v).length = v := by simp [keysRight,allKeys]

theorem key_left {n k v : ℕ} (x : Bits (n*(k+v))) (a : Fin n) :
    keyRows (keysLeft k v) x a = keyRows (allKeys k) (leftRows x) a := by
  unfold keyRows keysLeft leftRows
  rw [key_map,row_flatten]
  rfl
theorem key_right {n k v : ℕ} (x : Bits (n*(k+v))) (a : Fin n) :
    keyRows (keysRight k v) x a = keyRows (allKeys v) (rightRows x) a := by
  unfold keyRows keysRight rightRows
  rw [key_map,row_flatten]
  rfl

def tagRows (n l : ℕ) : Bits (n*l) := flattenRows (fun a : Fin n => encode l a.val)

theorem tagged_keys (n l : ℕ) (hn : n  ≤  2^l) (a : Fin n) :
    keyRows (allKeys l) (tagRows n l) a = a.val := by
  unfold keyRows tagRows
  rw [row_flatten,key_encode]
  exact a.isLt.trans_le hn

theorem constantCircuit (n m : ℕ) (x : Bits m) :
    ∃ c : Circuit n m, c.size  ≤  m ∧ ∀ y, c.eval y = x := by
  let fs : Fin m → Formula n := fun j => .lit (x j)
  obtain ⟨c,hc,he⟩ := compile_formulas (inputCircuit n) fs
  refine ⟨c,?_,?_⟩
  · have hs : (inputCircuit n).size = 0 := rfl
    have h := formula_sum_le fs 1 (fun j => by rfl)
    omega
  · intro y
    funext j
    rw [he]
    rfl
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def Sorter (K : ℕ) : Prop :=
  ∀ (n w : ℕ) (ks : List (Fin w)), ∃ c : Circuit (n*w) (n*w),
    c.size  ≤  K*(12*ks.length+1+8*w)*n*Nat.clog 2 n ∧
    ∀ x : Bits (n*w), Monotone (keyRows ks (c.eval x)) ∧
      ∃ e : Equiv.Perm (Fin n), ∀ a, row (c.eval x) a = row x (e a)

theorem fold_perm_group {n k v : ℕ} (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op]
    (keys keys' : Bits (n*k)) (vals vals' : Bits (n*v))
    (e : Equiv.Perm (Fin n))
    (hk : ∀ a, row keys' a = row keys (e a))
    (hv : ∀ a, row vals' a = row vals (e a)) (a : Fin n) (j : Fin v) :
    (groupSet (keyRows (allKeys k) keys') a).fold op false (fun b => row vals' b j) =
      (groupSet (keyRows (allKeys k) keys) (e a)).fold op false (fun b => row vals b j) := by
  classical
  have heq : (groupSet (keyRows (allKeys k) keys') a).image e =
      groupSet (keyRows (allKeys k) keys) (e a) := by
    ext b
    change b ∈ (groupSet (keyRows (allKeys k) keys') a).image e ↔ b ∈ groupSet (keyRows (allKeys k) keys) (e a)
    rw [Finset.mem_image]
    constructor
    · rintro ⟨c,hc,rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have hh := (Finset.mem_filter.mp hc).2
      simpa only [keyRows,hk] using hh
    · intro hb
      obtain ⟨c,rfl⟩ := e.surjective b
      have hh := (Finset.mem_filter.mp hb).2
      refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
      simpa only [keyRows,hk] using hh
  rw [← heq,Finset.fold_image e.injective.injOn]
  apply Finset.fold_congr
  intro b _
  simp [hv]

theorem row_left {n k v : ℕ} (x : Bits (n*(k+v))) (a : Fin n) :
    row (leftRows x) a = row x a ∘ Fin.castAdd v := by simp [leftRows,Function.comp_def]
theorem row_right {n k v : ℕ} (x : Bits (n*(k+v))) (a : Fin n) :
    row (rightRows x) a = row x a ∘ Fin.natAdd k := by simp [rightRows,Function.comp_def]

theorem left_perm {n k v : ℕ} (x y : Bits (n*(k+v))) (e : Equiv.Perm (Fin n))
    (h : ∀ a, row y a = row x (e a)) (a : Fin n) :
    row (leftRows y) a = row (leftRows x) (e a) := by rw [row_left,row_left,h]
theorem right_perm {n k v : ℕ} (x y : Bits (n*(k+v))) (e : Equiv.Perm (Fin n))
    (h : ∀ a, row y a = row x (e a)) (a : Fin n) :
    row (rightRows y) a = row (rightRows x) (e a) := by rw [row_right,row_right,h]

theorem group_aggregate (K : ℕ) (hsort : Sorter K) (n k v : ℕ) (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op] (hid : ∀ b, op b false = b) :
    ∃ c : Circuit (n*k+n*v) (n*v),
      c.size  ≤  n*Nat.clog 2 n +
        K*(12*k+1+8*(Nat.clog 2 n+(k+v)))*n*Nat.clog 2 n +
        2*(1+6*k+20*v)*n +
        K*(12*Nat.clog 2 n+1+8*(Nat.clog 2 n+v))*n*Nat.clog 2 n ∧
      ∀ (keys : Bits (n*k)) (vals : Bits (n*v)) (a : Fin n) (j : Fin v),
        row (c.eval (pairBits keys vals)) a j =
          (groupSet (keyRows (allKeys k) keys) a).fold op false (fun b => row vals b j) := by
  let l := Nat.clog 2 n
  let ks : List (Fin (l+(k+v))) := (keysLeft k v).map (Fin.natAdd l)
  have hks : ks.length = k := by simp [ks]
  obtain ⟨tag,ht,hte⟩ := constantCircuit (n*k+n*v) (n*l) (tagRows n l)
  let pack := compose (parallel tag (joinRowsCircuit n k v)) (joinRowsCircuit n l (k+v))
  obtain ⟨s,hs,hse⟩ := hsort n (l+(k+v)) ks
  obtain ⟨agg,ha,hae⟩ := segment_aggregate n k v (allKeys k) op hid
  let split := parallel (leftRowsCircuit n k v) (rightRowsCircuit n k v)
  let data := compose (rightRowsCircuit n l (k+v)) (compose split agg)
  let recombine := compose (parallel (leftRowsCircuit n l (k+v)) data) (joinRowsCircuit n l v)
  obtain ⟨u,hu,hue⟩ := hsort n (l+v) (keysLeft l v)
  let c := compose pack (compose s (compose recombine (compose u (rightRowsCircuit n l v))))
  refine ⟨c,?_,?_⟩
  · have hpack : pack.size  ≤  n*l := by simpa [pack,compose_size] using ht
    have hre : recombine.size = agg.size := by simp [recombine,data,split,compose_size]
    simp only [c,compose_size,rightRows_size,Nat.add_zero]
    rw [hre]
    simp only [allKeys_length] at ha
    rw [hks] at hs
    simp only [keysLeft_length] at hu
    simpa only [Nat.add_assoc,l] using Nat.add_le_add hpack (Nat.add_le_add hs (Nat.add_le_add ha hu))
  · intro keys vals a j
    let packed := joinRows (tagRows n l) (joinRows keys vals)
    have hp : pack.eval (pairBits keys vals) = packed := by simp [pack,compose_eval,hte,packed]
    let sorted := s.eval packed
    obtain ⟨hsm,e,he⟩ := hse packed
    change Monotone (keyRows ks sorted) at hsm
    change ∀ a, row sorted a = row packed (e a) at he
    let tags := leftRows sorted
    let y := rightRows sorted
    let keys' := leftRows y
    let vals' := rightRows y
    have htag (b : Fin n) : row tags b = row (tagRows n l) (e b) := by
      unfold tags
      rw [left_perm packed sorted e he,left_join]
    have hy (b : Fin n) : row y b = row (joinRows keys vals) (e b) := by
      unfold y
      rw [right_perm packed sorted e he,right_join]
    have hk (b : Fin n) : row keys' b = row keys (e b) := by
      unfold keys'
      rw [row_left,hy,← row_left,left_join]
    have hv (b : Fin n) : row vals' b = row vals (e b) := by
      unfold vals'
      rw [row_right,hy,← row_right,right_join]
    have hkm : Monotone (keyRows (allKeys k) keys') := by
      intro b d hbd
      have h := hsm hbd
      have hkey (b : Fin n) : keyRows ks sorted b = keyRows (allKeys k) keys' b := by
        change key ((keysLeft k v).map (Fin.natAdd l)) (row sorted b) = _
        rw [key_map,← row_right]
        exact key_left y b
      rwa [hkey,hkey] at h
    let results := agg.eval (pairBits keys' vals')
    have hres (b : Fin n) (i : Fin v) : row results b i =
        (groupSet (keyRows (allKeys k) keys) (e b)).fold op false (fun d => row vals d i) := by
      exact (hae keys' vals' hkm b i).trans (fold_perm_group op keys keys' vals vals' e hk hv b i)
    let combined := joinRows tags results
    have hre : recombine.eval sorted = combined := by
      simp [recombine,data,split,compose_eval,combined,tags,results,keys',vals',y]
    let out := u.eval combined
    obtain ⟨hum,p,hp'⟩ := hue combined
    change Monotone (keyRows (keysLeft l v) out) at hum
    change ∀ b, row out b = row combined (p b) at hp'
    have htags (b : Fin n) : keyRows (keysLeft l v) out b = (e (p b)).val := by
      rw [key_left]
      unfold keyRows
      rw [left_perm combined out p hp',left_join]
      change key (allKeys l) (row tags (p b)) = _
      rw [htag]
      exact tagged_keys n l (Nat.le_pow_clog (by decide) n) _
    have hmono : Monotone (p.trans e) := by
      intro b d hbd
      have h := hum hbd
      rw [htags,htags] at h
      exact h
    have hstrict := hmono.strictMono_of_injective (p.trans e).injective
    have heq : e (p a) = a := le_antisymm (hstrict.le_id a) (hstrict.id_le a)
    have hfinal : c.eval (pairBits keys vals) = rightRows out := by
      simp only [c,compose_eval,hp,hre,rightRows_eval,out,sorted,combined]
    rw [hfinal,right_perm combined out p hp',right_join,hres,heq]

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def concatRows {m q k : ℕ} (x : Bits (m*k)) (y : Bits (q*k)) : Bits ((m+q)*k) :=
  flattenRows (Fin.addCases (row x) (row y))

@[simp] theorem concat_left {m q k : ℕ} (x : Bits (m*k)) (y : Bits (q*k)) (a : Fin m) :
    row (concatRows x y) (Fin.castAdd q a) = row x a := by simp [concatRows]
@[simp] theorem concat_right {m q k : ℕ} (x : Bits (m*k)) (y : Bits (q*k)) (a : Fin q) :
    row (concatRows x y) (Fin.natAdd m a) = row y a := by simp [concatRows]

def concatRowsCircuit (m q k : ℕ) : Circuit (m*k+q*k) ((m+q)*k) :=
  wireCircuit (fun j => let p := finProdFinEquiv.symm j
    Fin.addCases (fun a => Fin.castAdd (q*k) (finProdFinEquiv (a,p.2)))
      (fun a => Fin.natAdd (m*k) (finProdFinEquiv (a,p.2))) p.1)

@[simp] theorem concatRows_size (m q k : ℕ) : (concatRowsCircuit m q k).size = 0 := rfl
@[simp] theorem concatRows_eval {m q k : ℕ} (x : Bits (m*k)) (y : Bits (q*k)) :
    (concatRowsCircuit m q k).eval (pairBits x y) = concatRows x y := by
  funext i
  obtain ⟨⟨a,j⟩,rfl⟩ := (finProdFinEquiv : Fin (m+q) × Fin k ≃ Fin ((m+q)*k)).surjective i
  simp only [concatRowsCircuit,wire_eval,Function.comp_def,Equiv.symm_apply_apply,concatRows,flattenRows]
  refine Fin.addCases (fun b => ?_) (fun b => ?_) a <;> simp [row]

def takeRowsCircuit (m q k : ℕ) : Circuit ((m+q)*k) (m*k) :=
  wireCircuit (fun j => let p := finProdFinEquiv.symm j
    finProdFinEquiv (Fin.castAdd q p.1,p.2))

@[simp] theorem takeRows_size (m q k : ℕ) : (takeRowsCircuit m q k).size = 0 := rfl
theorem takeRows_eval {m q k : ℕ} (x : Bits ((m+q)*k)) (a : Fin m) :
    row ((takeRowsCircuit m q k).eval x) a = row x (Fin.castAdd q a) := by
  funext j
  simp only [takeRowsCircuit,wire_eval,Function.comp_def,row,Equiv.symm_apply_apply]

def zeros (n : ℕ) : Bits n := fun _ => false

theorem fold_group_zero_left {m q k v : ℕ} (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op] (hid : ∀ b, op b false = b)
    (labels : Bits (m*k)) (query : Bits (q*k)) (vals : Bits (q*v)) (a : Fin m) (j : Fin v) :
    (groupSet (keyRows (allKeys k) (concatRows labels query)) (Fin.castAdd q a)).fold op false
      (fun b => row (concatRows (zeros (m*v)) vals) b j) =
    (Finset.univ.filter (fun b : Fin q => keyRows (allKeys k) query b = keyRows (allKeys k) labels a)).fold op false
      (fun b => row vals b j) := by
  classical
  let S := groupSet (keyRows (allKeys k) (concatRows labels query)) (Fin.castAdd q a)
  let T := (Finset.univ : Finset (Fin q)).filter
    (fun b => keyRows (allKeys k) query b = keyRows (allKeys k) labels a)
  let f := fun b => row (concatRows (zeros (m*v)) vals) b j
  have hz (b : Fin m) : f (Fin.castAdd q b) = false := by unfold f; rw [concat_left]; rfl
  have hT : T.image (Fin.natAdd m) = S.filter (fun b => m  ≤  b.val) := by
    ext b
    rw [Finset.mem_image,Finset.mem_filter]
    refine Fin.addCases (fun c => ?_) (fun c => ?_) b
    · have hc := c.isLt
      constructor
      · rintro ⟨d,_,hd⟩
        have hh := congrArg Fin.val hd
        simp at hh
        omega
      · intro h; have hh := h.2; simp at hh; omega
    · constructor
      · rintro ⟨d,hd,he⟩
        have hde : d = c := by
          apply Fin.ext
          have h := congrArg Fin.val he
          simp at h
          omega
        subst d
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,by simp⟩
        have ht := (Finset.mem_filter.mp hd).2
        simpa [S,keyRows] using ht
      · intro h
        refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
        have ht := (Finset.mem_filter.mp h.1).2
        simpa [keyRows] using ht
  have hfilter : ∀ U : Finset (Fin (m+q)), U.fold op false f =
      (U.filter (fun b => m  ≤  b.val)).fold op false f := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert b U hb ih =>
      rw [Finset.fold_insert hb]
      by_cases h : m  ≤  b.val
      · rw [Finset.filter_insert,if_pos h,Finset.fold_insert (by simp [hb]),ih]
      · rw [Finset.filter_insert,if_neg h,ih]
        have hb' : b.val < m := by omega
        let c : Fin m := ⟨b.val,hb'⟩
        have he : Fin.castAdd q c = b := Fin.ext rfl
        rw [← he,hz]
        exact (Std.Commutative.comm (op:=op) _ _).trans (hid _)
  change S.fold op false f = _
  rw [hfilter S,← hT,Finset.fold_image (Fin.natAdd_injective q m).injOn]
  apply Finset.fold_congr
  intro b _
  simp [f,Function.comp_def]

def AggregateBound (K n k v : ℕ) : ℕ :=
  n*Nat.clog 2 n +
  K*(12*k+1+8*(Nat.clog 2 n+(k+v)))*n*Nat.clog 2 n +
  2*(1+6*k+20*v)*n +
  K*(12*Nat.clog 2 n+1+8*(Nat.clog 2 n+v))*n*Nat.clog 2 n

theorem lookup_aggregate (K : ℕ) (hsort : Sorter K) (m q k v : ℕ)
    (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op] (hid : ∀ b, op b false = b) :
    ∃ c : Circuit ((q*k+q*v)+m*k) (m*v), c.size  ≤  m*v+AggregateBound K (m+q) k v ∧
      ∀ (query : Bits (q*k)) (vals : Bits (q*v)) (labels : Bits (m*k)) (a : Fin m) (j : Fin v),
        row (c.eval (pairBits (pairBits query vals) labels)) a j =
        (Finset.univ.filter (fun b : Fin q => keyRows (allKeys k) query b = keyRows (allKeys k) labels a)).fold op false
          (fun b => row vals b j) := by
  let z := q*k+q*v
  let input := z+m*k
  let queryC : Circuit input (q*k) :=
    wireCircuit (fun j => Fin.castAdd (m*k) (Fin.castAdd (q*v) j))
  let valsC : Circuit input (q*v) :=
    wireCircuit (fun j => Fin.castAdd (m*k) (Fin.natAdd (q*k) j))
  let labelsC : Circuit input (m*k) := wireCircuit (Fin.natAdd z)
  obtain ⟨zeroC,hzero,hze⟩ := constantCircuit input (m*v) (zeros (m*v))
  let keyC := compose (parallel labelsC queryC) (concatRowsCircuit m q k)
  let valC := compose (parallel zeroC valsC) (concatRowsCircuit m q v)
  obtain ⟨agg,ha,hae⟩ := group_aggregate K hsort (m+q) k v op hid
  let c := compose (parallel keyC valC) (compose agg (takeRowsCircuit m q v))
  refine ⟨c,?_,?_⟩
  · simp [c,keyC,valC,labelsC,queryC,valsC,compose_size]
    exact Nat.add_le_add hzero ha
  · intro query vals labels a j
    have hkey : keyC.eval (pairBits (pairBits query vals) labels) = concatRows labels query := by
      simp [keyC,labelsC,queryC,compose_eval,Function.comp_def,z]
    have hval : valC.eval (pairBits (pairBits query vals) labels) = concatRows (zeros (m*v)) vals := by
      simp [valC,valsC,compose_eval,hze,Function.comp_def]
    simp only [c,compose_eval,parallel_eval,hkey,hval,takeRows_eval,hae]
    exact fold_group_zero_left op hid labels query vals a j
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof

theorem aggregate_bound (K n k v L : ℕ) (hl : Nat.clog 2 n  ≤  L) :
    AggregateBound K n k v  ≤  100*(K+1)*n*(k+v+L+1)*(L+1) := by
  let S := k+v+L+1
  let M := (K+1)*n*S*(L+1)
  have h1 : n*Nat.clog 2 n  ≤  M := by
    have h := Nat.mul_le_mul (show n  ≤  (K+1)*n*S by
      calc n  ≤  (K+1)*n := by nlinarith
           _  ≤  (K+1)*n*S := Nat.le_mul_of_pos_right _ (by dsimp [S]; omega)) (show Nat.clog 2 n ≤ L+1 by omega)
    exact h
  have h2 : K*(12*k+1+8*(Nat.clog 2 n+(k+v)))*n*Nat.clog 2 n  ≤  21*M := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show K ≤ K+1 by omega)
      (show 12*k+1+8*(Nat.clog 2 n+(k+v))  ≤  21*S by dsimp [S]; omega)) (Nat.le_refl n))
      (show Nat.clog 2 n  ≤  L+1 by omega)
    calc
      _  ≤  (K+1)*(21*S)*n*(L+1) := h
      _ = 21*M := by dsimp [M]; ring
  have h3 : 2*(1+6*k+20*v)*n  ≤  40*M := by
    have h : 1+6*k+20*v  ≤  20*S := by dsimp [S]; omega
    calc
      _  ≤  2*(20*S)*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = 40*(n*S) := by ring
      _  ≤  40*M := by
        apply Nat.mul_le_mul_left
        dsimp [M]
        calc n*S  ≤  (K+1)*n*S := Nat.mul_le_mul_right _ (by nlinarith)
             _  ≤  (K+1)*n*S*(L+1) := Nat.le_mul_of_pos_right _ (by omega)
  have h4 : K*(12*Nat.clog 2 n+1+8*(Nat.clog 2 n+v))*n*Nat.clog 2 n  ≤  21*M := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show K ≤ K+1 by omega)
      (show 12*Nat.clog 2 n+1+8*(Nat.clog 2 n+v)  ≤  21*S by dsimp [S]; omega)) (Nat.le_refl n))
      (show Nat.clog 2 n ≤ L+1 by omega)
    calc _  ≤  (K+1)*(21*S)*n*(L+1) := h
         _ = 21*M := by dsimp [M]; ring
  have he : 100*(K+1)*n*(k+v+L+1)*(L+1) = 100*M := by dsimp [M,S]; ring
  rw [he]
  unfold AggregateBound
  omega

theorem lookup_bound (K n q k v N L : ℕ) (hn : n+q ≤ N) (hl : Nat.clog 2 N ≤ L) :
    n*v+AggregateBound K (n+q) k v  ≤  101*(K+1)*N*(k+v+L+1)*(L+1) := by
  have hlog := (Nat.clog_mono_right 2 hn).trans hl
  have h := aggregate_bound K (n+q) k v L hlog
  let M := (K+1)*N*(k+v+L+1)*(L+1)
  have hA : AggregateBound K (n+q) k v  ≤  100*M := by
    apply h.trans
    dsimp [M]
    calc 100*(K+1)*(n+q)*(k+v+L+1)*(L+1)
         ≤  100*(K+1)*N*(k+v+L+1)*(L+1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))
      _ = _ := by ring
  have hV : n*v  ≤  M := by
    calc n*v  ≤  N*(k+v+L+1) := Nat.mul_le_mul (by omega) (by omega)
      _  ≤  (K+1)*N*(k+v+L+1) := Nat.mul_le_mul_right _ (by nlinarith)
      _  ≤  M := Nat.le_mul_of_pos_right _ (by omega)
  have he : 101*(K+1)*N*(k+v+L+1)*(L+1) = 101*M := by dsimp [M]; ring
  rw [he]
  omega
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def ctxKeys {q k v : ℕ} (ctx : Bits (q*k+q*v)) : Bits (q*k) :=
  fun j => ctx (Fin.castAdd (q*v) j)
def ctxVals {q k v : ℕ} (ctx : Bits (q*k+q*v)) : Bits (q*v) :=
  fun j => ctx (Fin.natAdd (q*k) j)

@[simp] theorem ctxKeys_pair {q k v : ℕ} (x : Bits (q*k)) (y : Bits (q*v)) :
    ctxKeys (q:=q) (k:=k) (v:=v) (pairBits x y) = x := by funext j; simp [ctxKeys]
@[simp] theorem ctxVals_pair {q k v : ℕ} (x : Bits (q*k)) (y : Bits (q*v)) :
    ctxVals (q:=q) (k:=k) (v:=v) (pairBits x y) = y := by funext j; simp [ctxVals]

theorem ctx_pair {q k v : ℕ} (ctx : Bits (q*k+q*v)) :
    pairBits (ctxKeys ctx) (ctxVals ctx) = ctx := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp [ctxKeys,ctxVals]

def lookupValue {q k v : ℕ} (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op]
    (ctx : Bits (q*k+q*v)) (label : Bits k) (j : Fin v) : Bool :=
  (Finset.univ.filter (fun b : Fin q => keyRows (allKeys k) (ctxKeys (v:=v) ctx) b = key (allKeys k) label)).fold
    op false (fun b => row (ctxVals (k:=k) ctx) b j)

def maskRecord {q k v : ℕ} (op : Bool → Bool → Bool)
    [Std.Commutative op] [Std.Associative op]
    (ctx : Bits (q*k+q*v)) (rec : Bits (1+k)) : Bits v :=
  fun j => lookupValue (q:=q) op ctx (rec ∘ Fin.natAdd 1) j

theorem small_mask_transform (K : ℕ) (hsort : Sorter K) (n q k v : ℕ)
    (op : Bool → Bool → Bool) [Std.Commutative op] [Std.Associative op]
    (hid : ∀ b, op b false = b) :
    ∃ c : Circuit ((q*k+q*v)+n*(1+k)) (n*v),
      c.size  ≤  2*(n*v)+AggregateBound K (n+q) k v ∧
      TransformSpec n (1+k) v (q*k+q*v) q (Fin.castAdd k (0:Fin 1)) (maskRecord (q:=q) op) c := by
  let z := q*k+q*v
  let inp := z+n*(1+k)
  obtain ⟨d,hd,hde⟩ := lookup_aggregate K hsort n q k v op hid
  let labelC := compose (wireCircuit (Fin.natAdd z)) (rightRowsCircuit n 1 k)
  let contextC : Circuit inp z := wireCircuit (Fin.castAdd (n*(1+k)))
  let pre := compose (parallel contextC labelC) d
  let both := parallel (wireCircuit (Fin.natAdd z)) pre
  let fs : Fin (n*v) → Formula (n*(1+k)+n*v) := fun j =>
    .and (.var (Fin.castAdd (n*v) (finProdFinEquiv
      ((finProdFinEquiv.symm j).1,Fin.castAdd k (0:Fin 1))))) (.var (Fin.natAdd (n*(1+k)) j))
  obtain ⟨c,hc,hce⟩ := compile_formulas both fs
  have hb : both.size = d.size := by simp [both,pre,labelC,contextC,compose_size]
  refine ⟨c,?_,?_⟩
  · have h := formula_sum_le fs 1 (fun j => by rfl)
    rw [hb] at hc
    omega
  · intro ctx x _ a j
    have hl : labelC.eval (pairBits ctx x) = rightRows x := by simp [labelC,compose_eval,Function.comp_def,z]
    have hctx : contextC.eval (pairBits ctx x) = ctx := by funext i; simp [contextC]
    have hp : pre.eval (pairBits ctx x) = d.eval (pairBits ctx (rightRows x)) := by
      simp [pre,compose_eval,hctx,hl]
    have hboth : both.eval (pairBits ctx x) = pairBits x (d.eval (pairBits ctx (rightRows x))) := by
      simp [both,Function.comp_def,hp,z]
    have hh : row (d.eval (pairBits ctx (rightRows x))) a j =
        maskRecord (q:=q) op ctx (row x a) j := by
      have h := hde (ctxKeys ctx) (ctxVals ctx) (rightRows x) a j
      rw [ctx_pair] at h
      rw [h]
      unfold maskRecord lookupValue keyRows
      rw [row_right]
    change c.eval (pairBits ctx x) (finProdFinEquiv (a,j)) = _
    rw [hce,hboth]
    simp only [fs,Equiv.symm_apply_apply,Formula.eval,pair_left,pair_right]
    change (marks (Fin.castAdd k (0:Fin 1)) x a && row (d.eval (pairBits ctx (rightRows x))) a j) = _
    rw [hh]
    cases h : marks (Fin.castAdd k (0:Fin 1)) x a <;> simp [h]

theorem fold_or_true {α : Type} (S : Finset α) (f : α → Bool) :
    S.fold Bool.or false f = true ↔ ∃ b ∈ S, f b = true := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.fold_insert ha,Bool.or_eq_true,ih]; simp

theorem marked_count_of_query {n q k w : ℕ} (hq : 1  ≤  q)
    (labels : Bits (n*k)) (queries : Bits (q*k)) (rec : Bits (n*w)) (j : Fin w)
    (hi : Function.Injective (keyRows (allKeys k) labels))
    (hm : ∀ a, marks j rec a = true ↔ ∃ b : Fin q,
      keyRows (allKeys k) queries b = keyRows (allKeys k) labels a) :
    (markedSet j rec).card  ≤  q := by
  classical
  have hex (a : Fin n) (ha : a ∈ markedSet j rec) :=
    (hm a).mp (Finset.mem_filter.mp ha).2
  let choose (a : Fin n) (ha : a ∈ markedSet j rec) := Classical.choose (hex a ha)
  have hch (a : Fin n) (ha : a ∈ markedSet j rec) :
      keyRows (allKeys k) queries (choose a ha) = keyRows (allKeys k) labels a :=
    Classical.choose_spec (hex a ha)
  let f (a : Fin n) : Fin q := if ha : a ∈ markedSet j rec then choose a ha else ⟨0,hq⟩
  have h := Finset.card_le_card_of_injOn (s:=markedSet j rec) (t:=Finset.univ) f
    (fun _ _ => Finset.mem_univ _) (by
      intro a ha b hb he
      change a ∈ markedSet j rec at ha
      change b ∈ markedSet j rec at hb
      simp only [f,dif_pos ha,dif_pos hb] at he
      apply hi
      rw [← hch a ha,← hch b hb,he])
  simpa using h

theorem mark_label_circuit (K : ℕ) (hsort : Sorter K) (n q k v : ℕ)
    (labels : Bits (n*k)) :
    ∃ c : Circuit (q*k+q*v) ((q*k+q*v)+n*(1+k)),
      c.size  ≤  q+2*(n*k)+n+AggregateBound K (n+q) k 1 ∧
      ∀ (ctx : Bits (q*k+q*v)), ∃ rec : Bits (n*(1+k)),
        c.eval ctx = pairBits ctx rec ∧
        (∀ a, row rec a ∘ Fin.natAdd 1 = row labels a) ∧
        ∀ a, marks (Fin.castAdd k (0:Fin 1)) rec a = true ↔ ∃ b : Fin q,
          keyRows (allKeys k) (ctxKeys (v:=v) ctx) b = keyRows (allKeys k) labels a := by
  let z := q*k+q*v
  obtain ⟨trueC,ht,hte⟩ := constantCircuit z (q*1) (fun _ => true)
  obtain ⟨labelC,hl,hle⟩ := constantCircuit z (n*k) labels
  obtain ⟨markC,hm,hme⟩ := lookup_aggregate K hsort n q k 1 Bool.or Bool.or_false
  let qc : Circuit z (q*k) := wireCircuit (Fin.castAdd (q*v))
  let p := parallel (parallel qc trueC) labelC
  let m := compose p markC
  let recC := compose (parallel m labelC) (joinRowsCircuit n 1 k)
  let c := retainInput recC
  refine ⟨c,?_,?_⟩
  · simp [c,recC,m,p,qc,compose_size]
    omega
  · intro ctx
    let mm := markC.eval (pairBits (pairBits (ctxKeys (v:=v) ctx) (fun _ => true)) labels)
    let recs := joinRows mm labels
    have hqc : qc.eval ctx = ctxKeys (v:=v) ctx := by simp [qc,wire_eval,Function.comp_def]; rfl
    have hm' : m.eval ctx = mm := by simp [m,p,compose_eval,hqc,hte,hle,mm]
    refine ⟨recs,?_,?_,?_⟩
    · simp [c,recC,compose_eval,hm',hle,recs]
    · intro a
      rw [← row_right,right_join]
    · intro a
      change row recs a (Fin.castAdd k (0:Fin 1)) = true ↔ _
      have hh : row recs a (Fin.castAdd k (0:Fin 1)) = row mm a 0 := by
        simp [recs,joinRows]
      rw [hh]
      change row (markC.eval _) a 0 = true ↔ _
      rw [hme]
      rw [fold_or_true]
      simp [row]
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def ScatterBound (K E N q k v L : ℕ) : ℕ :=
  q+2*(N*k)+N+AggregateBound K (N+q) k 1 +
    202*(K+1)*((E+1)*q)*(k+v+L+1)*(L+1) +
    3000000*N*(Nat.clog 2 N+2+(1+k)+v)

theorem sparse_scatter (K E q k v L t : ℕ) (hsort : Sorter K) (hE : 1 ≤ E)
    (hq : 1 ≤ q) (hex : ExpanderFamily E q)
    (hl : Nat.clog 2 ((E+1)*q) ≤ L)
    (labels : Bits ((6^t)*k)) (hi : Function.Injective (keyRows (allKeys k) labels))
    (op : Bool → Bool → Bool) [Std.Commutative op] [Std.Associative op]
    (hid : ∀ b, op b false = b) :
    ∃ c : Circuit (q*k+q*v) ((6^t)*v), c.size  ≤  ScatterBound K E (6^t) q k v L ∧
      ∀ (ctx : Bits (q*k+q*v)) a j,
        row (c.eval ctx) a j = lookupValue (q:=q) op ctx (row labels a) j := by
  let N := 6^t
  let B := 202*(K+1)*((E+1)*q)*(k+v+L+1)*(L+1)
  have hbase : ∀ n : ℕ, n  ≤  max 1 (E*q) →
      ∃ c : Circuit ((q*k+q*v)+n*(1+k)) (n*v), c.size  ≤  B ∧
        TransformSpec n (1+k) v (q*k+q*v) q (Fin.castAdd k (0:Fin 1)) (maskRecord (q:=q) op) c := by
    intro n hn
    obtain ⟨c,hc,he⟩ := small_mask_transform K hsort n q k v op hid
    have hEq : 1 ≤ E*q := Nat.mul_pos hE hq
    have hN : n+q ≤ (E+1)*q := by
      rw [max_eq_right hEq] at hn
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have h := lookup_bound K n q k v ((E+1)*q) L hN hl
    have hB : B = 2*(101*(K+1)*((E+1)*q)*(k+v+L+1)*(L+1)) := by dsimp [B]; ring
    refine ⟨c,?_,he⟩
    rw [hB]
    omega
  obtain ⟨m,hm,hme⟩ := mark_label_circuit K hsort N q k v labels
  obtain ⟨d,hd,hde⟩ := sparse_recursion E q (1+k) v (q*k+q*v) B
    (Fin.castAdd k (0:Fin 1)) (maskRecord (q:=q) op) hex hbase t
  let c := compose m d
  refine ⟨c,?_,?_⟩
  · rw [compose_size]
    unfold ScatterBound
    change m.size+d.size  ≤  q+2*(N*k)+N+AggregateBound K (N+q) k 1+B+
      3000000*N*(Nat.clog 2 N+2+(1+k)+v)
    change d.size  ≤  B+3000000*N*(Nat.clog 2 N+2+(1+k)+v) at hd
    omega
  · intro ctx a j
    obtain ⟨recs,hrec,hlabel,hmark⟩ := hme ctx
    have hcnt := marked_count_of_query hq labels (ctxKeys ctx) recs
      (Fin.castAdd k (0:Fin 1)) hi hmark
    have h := hde ctx recs hcnt a j
    rw [show c.eval ctx = d.eval (pairBits ctx recs) by rw [compose_eval,hrec]]
    rw [h]
    unfold maskRecord
    rw [hlabel]
    by_cases hh : marks (Fin.castAdd k (0:Fin 1)) recs a = true
    · simp [hh]
    · have hn : ¬ ∃ b : Fin q, keyRows (allKeys k) (ctxKeys (v:=v) ctx) b =
          keyRows (allKeys k) labels a := fun he => hh ((hmark a).mpr he)
      have he : (Finset.univ.filter (fun b : Fin q =>
          keyRows (allKeys k) (ctxKeys (v:=v) ctx) b = key (allKeys k) (row labels a))) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        exact hn ⟨b,(Finset.mem_filter.mp hb).2⟩
      have hh' : marks (Fin.castAdd k (0:Fin 1)) recs a = false := by
        cases hv : marks (Fin.castAdd k (0:Fin 1)) recs a <;> simp_all
      simp [hh',lookupValue,he]
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

theorem bitNat_concat {a b : ℕ} (x : Bits a) (y : Bits b) :
    bitNat (pairBits x y) = bitNat x * 2^b + bitNat y := by
  unfold bitNat
  rw [Fin.sum_univ_add,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    have hh := j.isLt
    have he : a+b-1-(Fin.castAdd b j).val = (a-1-j.val)+b := by simp; omega
    rw [pair_left,he,pow_add]
    split <;> simp_all
  · apply Finset.sum_congr rfl
    intro j _
    have he : a+b-1-(Fin.natAdd a j).val = b-1-j.val := by
      have := j.isLt; simp; omega
    rw [pair_right,he]

@[simp] theorem bitNat_zero (n : ℕ) : bitNat (fun _ : Fin n => false) = 0 := by simp [bitNat]

theorem encode_concat (a b : ℕ) (i : Fin (2^a)) (j : Fin (2^b)) :
    encode (a+b) (i.val*2^b+j.val) = pairBits (encode a i.val) (encode b j.val) := by
  apply key_injective_all
  rw [key_all,key_all,bitNat_concat,bitNat_encode _ _ i.isLt,bitNat_encode _ _ j.isLt]
  apply bitNat_encode
  rw [pow_add]
  have hi : i.val+1  ≤  2^a := i.isLt
  have hh := Nat.mul_le_mul_right (2^b) hi
  rw [Nat.add_mul,Nat.one_mul] at hh
  omega

def decodeFormula (q b : ℕ) (a : Fin q) (j : Fin (2^b)) : Formula (q*b) :=
  Formula.all (List.ofFn fun l : Fin b =>
    if encode b j.val l then Formula.var (finProdFinEquiv (a,l))
    else Formula.neg (Formula.var (finProdFinEquiv (a,l))))

theorem decodeFormula_eval (q b : ℕ) (x : Bits (q*b)) (a : Fin q) (j : Fin (2^b)) :
    (decodeFormula q b a j).eval x = true ↔ bitNat (row x a) = j.val := by
  unfold decodeFormula
  rw [all_eval]
  have he : (∀ f ∈ List.ofFn (fun l : Fin b =>
      if encode b j.val l then Formula.var (finProdFinEquiv (a,l))
      else Formula.neg (Formula.var (finProdFinEquiv (a,l)))), f.eval x = true) ↔
        row x a = encode b j.val := by
    constructor
    · intro h
      funext l
      have hh := h _ (List.mem_ofFn.mpr ⟨l,rfl⟩)
      change x (finProdFinEquiv (a,l)) = encode b j.val l
      cases henc : encode b j.val l <;> simp [henc,Formula.eval] at hh ⊢ <;>
        cases hv : x (finProdFinEquiv (a,l)) <;> simp_all
    · intro h f hf
      obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hf
      have hl := congrFun h l
      change x (finProdFinEquiv (a,l)) = _ at hl
      cases he : encode b j.val l <;> simp [he,Formula.eval,hl]
  rw [he]
  constructor
  · intro h
    rw [h,bitNat_encode _ _ j.isLt]
  · intro h
    apply key_injective_all
    rw [key_all,key_all,h,bitNat_encode _ _ j.isLt]

theorem decodeFormula_cost (q b : ℕ) (a : Fin q) (j : Fin (2^b)) :
    (decodeFormula q b a j).cost  ≤  1+2*b := by
  unfold decodeFormula
  have h := all_cost (List.ofFn fun l : Fin b =>
    if encode b j.val l then Formula.var (finProdFinEquiv (a,l))
    else Formula.neg (Formula.var (finProdFinEquiv (a,l)))) 1 (by
      intro f hf
      obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hf
      split <;> simp [Formula.cost])
  simpa using h

theorem decode_circuit (q b : ℕ) :
    ∃ c : Circuit (q*b) (q*2^b), c.size  ≤  (1+2*b)*(q*2^b) ∧
      ∀ (x : Bits (q*b)) a j, row (c.eval x) a j = true ↔ bitNat (row x a) = j.val := by
  let fs : Fin (q*2^b) → Formula (q*b) :=
    fun j => decodeFormula q b (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  obtain ⟨c,hc,he⟩ := compile_formulas (inputCircuit (q*b)) fs
  have hb := formula_sum_le fs (1+2*b) (by intro j; exact decodeFormula_cost _ _ _ _)
  refine ⟨c,?_,?_⟩
  · change c.size  ≤  0+_ at hc
    omega
  · intro x a j
    change c.eval x (finProdFinEquiv (a,j)) = true ↔ _
    rw [he,input_eval]
    simp only [fs,Equiv.symm_apply_apply]
    exact decodeFormula_eval q b x a j

theorem query_context (q a b : ℕ) :
    ∃ c : Circuit (q*(a+b)) (q*(3+a)+q*2^b),
      c.size  ≤  q*3+(1+2*b)*(q*2^b) ∧
      ∀ (x : Bits (q*(a+b))), ∃ keys : Bits (q*(3+a)), ∃ vals : Bits (q*2^b),
        c.eval x = pairBits keys vals ∧
        (∀ t, bitNat (row keys t) = bitNat (row (leftRows x) t)) ∧
        (∀ t j, row vals t j = true ↔ bitNat (row (rightRows x) t) = j.val) := by
  obtain ⟨pad,hp,hpe⟩ := constantCircuit (q*(a+b)) (q*3) (fun _ => false)
  obtain ⟨dec,hd,hde⟩ := decode_circuit q b
  let keysC := compose (parallel pad (leftRowsCircuit q a b)) (joinRowsCircuit q 3 a)
  let valsC := compose (rightRowsCircuit q a b) dec
  let c := parallel keysC valsC
  refine ⟨c,?_,?_⟩
  · simp [c,keysC,valsC,compose_size]; omega
  · intro x
    let keys := joinRows (n:=q) (fun _ : Fin (q*3) => false) (leftRows x)
    let vals := dec.eval (rightRows x)
    have hk : keysC.eval x = keys := by simp [keysC,compose_eval,hpe,keys]
    refine ⟨keys,vals,by simp [c,hk,valsC,vals,compose_eval],?_,?_⟩
    · intro t
      change bitNat (row (joinRows (n:=q) (fun _ : Fin (q*3) => false) (leftRows x)) t) = _
      rw [joinRows,row_flatten,bitNat_concat]
      simp [row,bitNat]
    · exact hde (rightRows x)

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

local instance : Std.Commutative Bool.xor := ⟨by intro a b; cases a <;> cases b <;> decide⟩

def asZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

theorem asZ2_xor (a b : Bool) : asZ2 (a ^^ b) = asZ2 a + asZ2 b := by
  cases a <;> cases b <;> decide

theorem fold_xor_sum {α : Type} (S : Finset α) (f : α → Bool) :
    asZ2 (S.fold Bool.xor false f) = ∑ a ∈ S, asZ2 (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [asZ2]
  | insert a S ha ih => rw [Finset.fold_insert ha,Finset.sum_insert ha,asZ2_xor,ih]

def labelRows (N k : ℕ) : Bits (N*k) := tagRows N k

def restrictRowsCircuit (B N v : ℕ) (h : B ≤ N) : Circuit (N*v) (B*v) :=
  wireCircuit fun j => let p := finProdFinEquiv.symm j
    finProdFinEquiv (Fin.castLE h p.1,p.2)

theorem restrictRows_eval {B N v : ℕ} (h : B ≤ N) (x : Bits (N*v)) (a : Fin B) :
    row ((restrictRowsCircuit B N v h).eval x) a = row x (Fin.castLE h a) := by
  funext j
  simp only [restrictRowsCircuit,wire_eval,Function.comp_def,row,Equiv.symm_apply_apply]

theorem block_mask (K E q a b L t : ℕ) (hsort : Sorter K) (hE : 1 ≤ E)
    (hq : 1 ≤ q) (hex : ExpanderFamily E q)
    (hl : Nat.clog 2 ((E+1)*q) ≤ L)
    (hB : 2^a ≤ 6^t) (hN : 6^t ≤ 2^(3+a)) :
    ∃ c : Circuit (q*(a+b)) (2^a*2^b),
      c.size  ≤  q*3+(1+2*b)*(q*2^b)+ScatterBound K E (6^t) q (3+a) (2^b) L ∧
      ∀ (x : Bits (q*(a+b))) (i : Fin (2^a)) (j : Fin (2^b)),
        asZ2 (row (c.eval x) i j) =
          ∑ p : Fin q, if bitNat (row x p) = i.val*2^b+j.val then (1:ZMod 2) else 0 := by
  let N := 6^t
  let k := 3+a
  let v := 2^b
  let labels := labelRows N k
  have hlabel (i : Fin N) : keyRows (allKeys k) labels i = i.val :=
    tagged_keys N k hN i
  have hi : Function.Injective (keyRows (allKeys k) labels) := by
    intro i j h
    rw [hlabel i,hlabel j] at h
    exact Fin.ext h
  obtain ⟨d,hd,hde⟩ := query_context q a b
  obtain ⟨s,hs,hse⟩ := sparse_scatter K E q k v L t hsort hE hq hex hl labels hi Bool.xor Bool.xor_false
  let c := compose d (compose s (restrictRowsCircuit (2^a) N v hB))
  refine ⟨c,?_,?_⟩
  · simp [c,compose_size,restrictRowsCircuit]
    change s.size  ≤  ScatterBound K E (6^t) q (3+a) (2^b) L at hs
    omega
  · intro x i j
    obtain ⟨keys,vals,hctx,hkey,hval⟩ := hde x
    have hout : row (c.eval x) i j =
        lookupValue (q:=q) Bool.xor (pairBits keys vals) (row labels (Fin.castLE hB i)) j := by
      simp only [c,compose_eval,hctx,restrictRows_eval,hse]
    rw [hout]
    unfold lookupValue
    simp only [ctxKeys_pair,ctxVals_pair]
    rw [fold_xor_sum]
    have hlabel' := hlabel (Fin.castLE hB i)
    change key (allKeys k) (row labels (Fin.castLE hB i)) = i.val at hlabel'
    rw [hlabel']
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    have hk : keyRows (allKeys k) keys p = bitNat (row (leftRows x) p) := by
      exact (key_all _).trans (hkey p)
    rw [hk]
    have hsplit : bitNat (row x p) =
        bitNat (row (leftRows x) p)*2^b + bitNat (row (rightRows x) p) := by
      have hrow : row x p = pairBits (row (leftRows x) p) (row (rightRows x) p) := by
        funext l
        refine Fin.addCases (fun z => ?_) (fun z => ?_) l <;> simp [row_left,row_right]
      rw [hrow,bitNat_concat]
    have hlo : bitNat (row (rightRows x) p) < 2^b := by
      rw [← binaryValue_all]
      simpa [allKeys] using binaryValue_lt (row (rightRows x) p) (allKeys b)
    have hv : row vals p j = true ↔ bitNat (row (rightRows x) p) = j.val := hval p j
    have heq : bitNat (row x p) = i.val*2^b+j.val ↔
        bitNat (row (leftRows x) p) = i.val ∧ bitNat (row (rightRows x) p) = j.val := by
      rw [hsplit]
      constructor
      · intro h
        have hh : bitNat (row (leftRows x) p) = i.val := by
          have he := congrArg (fun n : ℕ => n / 2^b) h
          rw [Nat.mul_comm (bitNat (row (leftRows x) p)),Nat.mul_add_div (Nat.pow_pos (by decide)),
              Nat.mul_comm i.val,Nat.mul_add_div (Nat.pow_pos (by decide))] at he
          rw [Nat.div_eq_of_lt hlo,Nat.div_eq_of_lt j.isLt,Nat.add_zero,Nat.add_zero] at he
          exact he
        refine ⟨hh,?_⟩
        rw [hh] at h
        omega
      · rintro ⟨hh,hl⟩
        rw [hh,hl]
    simp only [heq]
    by_cases hh : bitNat (row (leftRows x) p) = i.val
    · simp [hh,asZ2,hv]
    · simp [hh]

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

theorem pow_clog_bound (p x : ℕ) (hp : 1<p) (hx : 1 ≤ x) :
    p^Nat.clog p x  ≤  p*x := by
  by_cases h : x=1
  · subst x; simp; omega
  · have h' : 1<x := by omega
    have hk : 1 ≤ Nat.clog p x := Nat.clog_pos hp h'
    have hsmall := Nat.pow_pred_clog_lt_self hp h'
    have hmul := Nat.mul_le_mul_right p hsmall.le
    rw [← Nat.pow_succ] at hmul
    have he : (Nat.clog p x).pred.succ = Nat.clog p x := Nat.succ_pred_eq_of_pos hk
    rw [he,Nat.mul_comm x p] at hmul
    exact hmul

theorem square_le_two_pow (h : ℕ) : h*h  ≤  2*2^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    by_cases hs : h<3
    · have hh : h=0 ∨ h=1 ∨ h=2 := by omega
      rcases hh with rfl|rfl|rfl <;> decide
    · have h3 : 3 ≤ h := by omega
      have hm := Nat.mul_le_mul_right h h3
      have hstep : (h+1)*(h+1)  ≤  2*(h*h) := by nlinarith
      calc (h+1)*(h+1)  ≤  2*(h*h) := hstep
           _  ≤  2*(2*2^h) := Nat.mul_le_mul_left _ ih
           _ = 2*2^(h+1) := by rw [pow_succ]; ring

def maskConstant (K E : ℕ) : ℕ :=
  500000000+60000*(K+1)+202*(K+1)*(E+1)*(Nat.clog 2 (E+1)+8)*(Nat.clog 2 (E+1)+2)

theorem mask_size_bound (K E h q a b N : ℕ)
    (hh : 1 ≤ h) (hq : q ≤ 2^h) (hab : a+b=h)
    (hN : N ≤ 6*2^a) (hv1 : h*h ≤ 2*2^b) (hv2 : 2^b ≤ 2*(h*h)) :
    q*3+(1+2*b)*(q*2^b)+ScatterBound K E N q (3+a) (2^b) (h+Nat.clog 2 (E+1))  ≤ 
      maskConstant K E * (2^h+q*h^3) := by
  let v := 2^b
  let k := 3+a
  let ell := Nat.clog 2 (E+1)
  let L := h+ell
  let P := 2^h+q*h^3
  have hp : 2^a*v=2^h := by dsimp [v]; rw [← pow_add,hab]
  have hNv : N*v ≤ 6*2^h := by
    calc N*v  ≤  (6*2^a)*v := Nat.mul_le_mul_right _ hN
      _ = 6*2^h := by rw [Nat.mul_assoc,hp]
  have hNh : N*(h*h)  ≤ 12*2^h := by
    calc N*(h*h)  ≤  N*(2*v) := Nat.mul_le_mul_left _ hv1
      _ = 2*(N*v) := by ring
      _  ≤  12*2^h := by omega
  have hk : k ≤ 4*h := by dsimp [k]; omega
  have ha : a ≤ h := by omega
  have hb : b ≤ h := by omega
  have hh2 : h ≤ h*h := Nat.le_mul_of_pos_right _ hh
  have hh3 : h*h ≤ h^3 := by
    rw [show h^3=(h*h)*h from by ring]
    exact Nat.le_mul_of_pos_right _ hh
  have hq3 : q ≤ q*h^3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hh)
  have hqh2 : q*(h*h) ≤ q*h^3 := Nat.mul_le_mul_left _ hh3
  have hNpow : N+q ≤ 2^(h+3) := by
    have h1 := Nat.pow_le_pow_right (by decide : 0<2) ha
    have h2 : N ≤ 6*2^h := hN.trans (Nat.mul_le_mul_left _ h1)
    rw [pow_add]
    norm_num
    omega
  have hlog : Nat.clog 2 (N+q) ≤ h+3 := (Nat.clog_le_iff_le_pow (by decide)).mpr hNpow
  have hlogN : Nat.clog 2 N ≤ 4*h :=
    ((Nat.clog_mono_right 2 (by omega : N ≤ N+q)).trans hlog).trans (by omega)
  have hlogL : L+1 ≤ (ell+2)*h := by
    dsimp [L]
    have h1 := Nat.mul_le_mul_left (ell+1) hh
    nlinarith
  have hv2' : v ≤ 2*(h*h) := hv2
  have hsbase : k+v+L+1 ≤ (ell+8)*(h*h) := by
    have h1 : ell*h ≤ ell*(h*h) := Nat.mul_le_mul_left _ hh2
    have h2 : ell ≤ ell*h := Nat.le_mul_of_pos_right _ hh
    dsimp [L]
    nlinarith
  have hdecode : q*3+(1+2*b)*(q*v) ≤ 9*P := by
    have hc : (1+2*b)*(q*v)  ≤  6*(q*h^3) := calc
      _  ≤  (3*h)*(q*(2*(h*h))) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hv2')
      _ = _ := by ring
    dsimp [P]
    omega
  have hmark0 : q+2*(N*k)+N ≤ 109*P := by
    have hk' : k ≤ 4*(h*h) := hk.trans (Nat.mul_le_mul_left _ hh2)
    have hn : N*k ≤ 4*(N*(h*h)) := calc
      _  ≤  N*(4*(h*h)) := Nat.mul_le_mul_left _ hk'
      _ = _ := by ring
    have hnn : N ≤ N*(h*h) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hh hh)
    dsimp [P]
    omega
  have hmark : AggregateBound K (N+q) k 1 ≤ 60000*(K+1)*P := by
    have h1 := aggregate_bound K (N+q) k 1 (h+3) hlog
    have h2 : k+1+(h+3)+1 ≤ 10*h := by omega
    have h3 : h+3+1 ≤ 5*h := by omega
    have h4 : 100*(K+1)*(N+q)*(k+1+(h+3)+1)*(h+3+1)
         ≤  5000*(K+1)*((N+q)*(h*h)) := calc
      _  ≤  100*(K+1)*(N+q)*(10*h)*(5*h) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3
      _ = _ := by ring
    have h5 : (N+q)*(h*h) ≤ 12*P := by
      rw [Nat.add_mul]
      dsimp [P]
      omega
    calc _  ≤  5000*(K+1)*((N+q)*(h*h)) := h1.trans h4
         _  ≤  5000*(K+1)*(12*P) := Nat.mul_le_mul_left _ h5
         _ = _ := by ring
  let Cbase := 202*(K+1)*(E+1)*(ell+8)*(ell+2)
  have hbase : 202*(K+1)*((E+1)*q)*(k+v+L+1)*(L+1) ≤ Cbase*P := by
    calc
      _  ≤  202*(K+1)*((E+1)*q)*((ell+8)*(h*h))*((ell+2)*h) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hsbase) hlogL
      _ = Cbase*(q*h^3) := by dsimp [Cbase]; ring
      _  ≤  Cbase*P := Nat.mul_le_mul_left _ (by dsimp [P]; omega)
  have hroute : 3000000*N*(Nat.clog 2 N+2+(1+k)+v) ≤ 468000000*P := by
    have he : Nat.clog 2 N+2+(1+k)+v ≤ 13*(h*h) := by omega
    calc
      _  ≤  3000000*N*(13*(h*h)) := Nat.mul_le_mul_left _ he
      _ = 39000000*(N*(h*h)) := by ring
      _  ≤  39000000*(12*2^h) := Nat.mul_le_mul_left _ hNh
      _  ≤  468000000*P := by dsimp [P]; omega
  change q*3+(1+2*b)*(q*v)+ScatterBound K E N q k v L  ≤  maskConstant K E*P
  unfold ScatterBound maskConstant
  have he : (500000000+60000*(K+1)+202*(K+1)*(E+1)*(Nat.clog 2 (E+1)+8)*(Nat.clog 2 (E+1)+2))*P =
      500000000*P+60000*(K+1)*P+Cbase*P := by dsimp [Cbase,ell]; ring
  rw [he]
  omega

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

theorem bitNat_cast {a b : ℕ} (h : a=b) (x : Bits b) :
    bitNat (fun i => x (Fin.cast h i)) = bitNat x := by
  subst b
  rfl

theorem bounded_mask (K E h q : ℕ) (hsort : Sorter K) (hE : 1 ≤ E)
    (hh : 1 ≤ h) (hq : q ≤ 2^h) (hex : ExpanderFamily E q) :
    ∃ c : Circuit (q*h) (2^h), c.size  ≤  maskConstant K E*(2^h+q*h^3) ∧
      ∀ (x : Bits (q*h)) (j : Fin (2^h)),
        asZ2 (c.eval x j) = ∑ p : Fin q, if bitNat (row x p) = j.val then (1:ZMod 2) else 0 := by
  by_cases hq0 : q=0
  · subst q
    obtain ⟨c,hc,he⟩ := constantCircuit (0*h) (2^h) (fun _ => false)
    refine ⟨c,?_,?_⟩
    · apply hc.trans
      have hpos : 1 ≤ maskConstant K E := by unfold maskConstant; omega
      simpa using Nat.le_mul_of_pos_left (2^h) hpos
    · intro x j
      simp [he,asZ2]
  · let b := min h (Nat.clog 2 (h*h))
    let a := h-b
    have hb : b ≤ h := min_le_left _ _
    have hab : a+b=h := by dsimp [a]; omega
    let N := 6^Nat.clog 6 (2^a)
    let t := Nat.clog 6 (2^a)
    let ell := Nat.clog 2 (E+1)
    let L := h+ell
    have hB : 2^a ≤ N := Nat.le_pow_clog (by decide) _
    have hN : N ≤ 6*2^a := pow_clog_bound 6 (2^a) (by decide) (Nat.pow_pos (by decide))
    have hN' : N ≤ 2^(3+a) := by
      rw [pow_add]
      norm_num
      omega
    have hlog : Nat.clog 2 ((E+1)*q) ≤ L := by
      apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      have he := Nat.le_pow_clog (by decide : 1<2) (E+1)
      calc (E+1)*q  ≤  2^ell * 2^h := Nat.mul_le_mul he hq
           _ = 2^L := by dsimp [L]; rw [← pow_add,Nat.add_comm]
    have hv1 : h*h ≤ 2*2^b := by
      dsimp [b]
      by_cases hc : h ≤ Nat.clog 2 (h*h)
      · rw [min_eq_left hc]
        exact square_le_two_pow h
      · rw [min_eq_right (by omega)]
        have hp := Nat.le_pow_clog (by decide : 1<2) (h*h)
        omega
    have hv2 : 2^b ≤ 2*(h*h) := by
      exact (Nat.pow_le_pow_right (by decide : 0<2) (min_le_right h (Nat.clog 2 (h*h)))).trans
        (pow_clog_bound 2 _ (by decide) (Nat.mul_pos hh hh))
    obtain ⟨d,hd,he⟩ := block_mask K E q a b L t hsort hE (by omega) hex hlog hB hN'
    have hin : q*(a+b)=q*h := by rw [hab]
    have hout : 2^a*2^b=2^h := by rw [← pow_add,hab]
    let c : Circuit (q*h) (2^h) := compose (wireCircuit (Fin.cast hin)) (compose d (wireCircuit (Fin.cast hout.symm)))
    refine ⟨c,?_,?_⟩
    · have hsz : c.size=d.size := by simp [c,compose_size]
      rw [hsz]
      exact hd.trans (mask_size_bound K E h q a b N hh hq hab hN hv1 hv2)
    · intro x j
      -- Relabel the exact same circuit by the input/output cardinality equalities.
      have hxe : c.eval x j = d.eval (fun z => x (Fin.cast hin z)) (Fin.cast hout.symm j) := by
        simp [c,compose_eval,Function.comp_def]
      rw [hxe]
      obtain ⟨⟨i,l⟩,hjl⟩ := (finProdFinEquiv : Fin (2^a) × Fin (2^b) ≃ Fin (2^a*2^b)).surjective (Fin.cast hout.symm j)
      rw [← hjl]
      change asZ2 (row (d.eval (fun z => x (Fin.cast hin z))) i l) = _
      rw [he]
      have hjv : j.val = i.val*2^b+l.val := by
        have h := congrArg Fin.val hjl
        simpa [finProdFinEquiv,Nat.add_comm,Nat.mul_comm] using h.symm
      rw [hjv]
      have hrow (p : Fin q) :
        bitNat (row (fun z => x (Fin.cast hin z)) p) = bitNat (row x p) := by
        -- the key width is transported along a+b=h
        have hrow' : row (fun z => x (Fin.cast hin z)) p =
            fun i : Fin (a+b) => row x p (Fin.cast hab i) := by
          funext i
          unfold row
          apply congrArg x
          apply Fin.ext
          simp [finProdFinEquiv,hab]
        rw [hrow']
        exact bitNat_cast hab (row x p)
      simp_rw [hrow]

end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof
noncomputable section

def rowSelectCircuit (n m h : ℕ) (f : Fin m → Fin n) : Circuit (n*h) (m*h) :=
  wireCircuit (fun i => let p := finProdFinEquiv.symm i
    finProdFinEquiv (f p.1,p.2))

@[simp] theorem rowSelect_size (n m h : ℕ) (f : Fin m → Fin n) :
    (rowSelectCircuit n m h f).size=0 := rfl
theorem rowSelect_eval {n m h : ℕ} (f : Fin m → Fin n) (x : Bits (n*h)) (a : Fin m) :
    row ((rowSelectCircuit n m h f).eval x) a = row x (f a) := by
  funext j
  simp only [rowSelectCircuit,wire_eval,Function.comp_def,row,Equiv.symm_apply_apply]

theorem xor_combine {n m : ℕ} (a b : Circuit n m) :
    ∃ c : Circuit n m, c.size ≤ a.size+b.size+16*m ∧
      ∀ x j, c.eval x j = (a.eval x j ^^ b.eval x j) := by
  let p := parallel a b
  let fs : Fin m → Formula (m+m) :=
    fun j => boolOp Bool.xor (Fin.castAdd m j) (Fin.natAdd m j)
  obtain ⟨c,hc,he⟩ := compile_formulas p fs
  have hb := formula_sum_le fs 16 (fun j => by change (boolOp Bool.xor (Fin.castAdd m j) (Fin.natAdd m j)).cost  ≤  16; rw [boolOp_cost])
  refine ⟨c,?_,?_⟩
  · rw [parallel_size] at hc
    omega
  · intro x j
    rw [he,parallel_eval]
    simp [fs,boolOp_eval]
    have hj : j.addNat m = Fin.natAdd m j := by apply Fin.ext; simp [Nat.add_comm]
    rw [hj,pair_right]

theorem unbounded_mask (K E h : ℕ) (hsort : Sorter K) (hE : 1 ≤ E)
    (hh : 1 ≤ h) (hex : ∀ q : ℕ, ExpanderFamily E q) (q : ℕ) :
    ∃ c : Circuit (q*h) (2^h), c.size  ≤  (2*maskConstant K E+16)*(2^h+q*h^3) ∧
      ∀ (x : Bits (q*h)) (j : Fin (2^h)),
        asZ2 (c.eval x j) = ∑ p : Fin q, if bitNat (row x p) = j.val then (1:ZMod 2) else 0 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    let N := 2^h
    let C := maskConstant K E
    let D := 2*C+16
    by_cases hq : q ≤ N
    · obtain ⟨c,hc,he⟩ := bounded_mask K E h q hsort hE hh hq (hex q)
      exact ⟨c,hc.trans (Nat.mul_le_mul_right _ (by omega)),he⟩
    · let r := q-N
      have hNr : N+r=q := by dsimp [r]; omega
      have hN : 1 ≤ N := Nat.pow_pos (by decide)
      have hr : r<q := by dsimp [r]; omega
      obtain ⟨a,ha,hae⟩ := bounded_mask K E h N hsort hE hh (by rfl) (hex N)
      obtain ⟨b,hb,hbe⟩ := ih r hr
      let f : Fin N → Fin q := fun j => Fin.cast hNr (Fin.castAdd r j)
      let g : Fin r → Fin q := fun j => Fin.cast hNr (Fin.natAdd N j)
      let c1 := compose (rowSelectCircuit q N h f) a
      let c2 := compose (rowSelectCircuit q r h g) b
      obtain ⟨c,hc,hce⟩ := xor_combine c1 c2
      have hc1 : c1.size=a.size := by simp [c1,compose_size]
      have hc2 : c2.size=b.size := by simp [c2,compose_size]
      refine ⟨c,?_,?_⟩
      · change c.size  ≤  D*(N+q*h^3)
        change a.size  ≤  C*(N+N*h^3) at ha
        change b.size  ≤  D*(N+r*h^3) at hb
        rw [hc1,hc2] at hc
        have hNh : N ≤ N*h^3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hh)
        have ha' : a.size ≤ 2*C*(N*h^3) := by
          calc a.size  ≤  C*(N+N*h^3) := ha
               _  ≤  C*(2*(N*h^3)) := Nat.mul_le_mul_left _ (by omega)
               _ = _ := by ring
        have hx : 16*N ≤ 16*(N*h^3) := Nat.mul_le_mul_left _ hNh
        have he : D*(N+q*h^3) = D*(N+r*h^3)+2*C*(N*h^3)+16*(N*h^3) := by
          rw [← hNr]
          dsimp [D]
          ring
        rw [he]
        omega
      · intro x j
        rw [hce,asZ2_xor]
        change asZ2 ((compose (rowSelectCircuit q N h f) a).eval x j) +
          asZ2 ((compose (rowSelectCircuit q r h g) b).eval x j) = _
        rw [compose_eval,compose_eval,hae,hbe]
        simp_rw [rowSelect_eval]
        let F : Fin q → ZMod 2 := fun p => if bitNat (row x p) = j.val then 1 else 0
        have he := Equiv.sum_comp (finCongr hNr) F
        rw [Fin.sum_univ_add] at he
        exact he
end
end ParityCircuitProof

open WitnessIsolation.AffineCollapse Finset ParityCircuitProof
namespace ParityCircuitProof

theorem ofFn_flattenRows {q h : ℕ} (f : Fin q → Bits h) :
    List.ofFn (flattenRows f) = (List.ofFn fun j : Fin q => List.ofFn (f j)).flatten := by
  rw [List.ofFn_mul (flattenRows f)]
  apply congrArg List.flatten
  apply congrArg (fun z : Fin q → List Bool => List.ofFn z)
  funext p
  apply congrArg (fun z : Fin h → Bool => List.ofFn z)
  funext j
  have hi : p.val*h+j.val < q*h := by
    have hp : p.val+1  ≤  q := p.isLt
    have h1 := Nat.mul_le_mul_right h hp
    rw [Nat.add_mul,Nat.one_mul] at h1
    have := j.isLt
    omega
  have he : (⟨p.val*h+j.val,hi⟩ : Fin (q*h)) = finProdFinEquiv (p,j) := by
    apply Fin.ext
    simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  rw [he]
  simp only [flattenRows,Equiv.symm_apply_apply]

theorem list_query_slice {n q w : ℕ} (x : Bits n) (f : Fin q → Bits w) (j : Fin (q*w)) :
    (List.ofFn x ++ (List.ofFn fun i : Fin q => List.ofFn (f i)).flatten).getD
      (Fin.natAdd n j).val false = flattenRows f j := by
  rw [← ofFn_flattenRows]
  have hlen : (List.ofFn x).length  ≤  (Fin.natAdd n j).val := by simp
  have hsub : (Fin.natAdd n j).val - (List.ofFn x).length = j.val := by simp
  rw [List.getD,List.getElem?_append_right hlen,hsub]
  simp

theorem flatten_cast {q a b : ℕ} (e : a=b) (f : (w : ℕ) → Fin q → Bits w) :
    (flattenRows (f a)) ∘ Fin.cast (congrArg (q*·) e.symm) = flattenRows (f b) := by
  subst b
  rfl
end ParityCircuitProof

open QAlgorithms ConstOverheadCompile.Main.Supplement.AppendixModels
open ParityCircuitProof WitnessIsolation.AffineCollapse

theorem solution :
    ∃ C d : ℕ, 0 < C ∧ 1  ≤  d ∧ ∀ h q : ℕ, 1  ≤  h →
      ∃ c : BoolCircuit (2 ^ h + q * Nat.clog 2 (2 ^ h)) (2 ^ h),
        c.size  ≤  C * (2 ^ h + q * h ^ d) ∧
        ∀ (x : Qubits (2 ^ h)) (i : Fin q → Fin (2 ^ h)) (j : Fin (2 ^ h)),
          (if c.eval (selectInput x i) j then (1 : ZMod 2) else 0) =
            ∑ k : Fin q, if i k = j then (1 : ZMod 2) else 0 := by
  obtain ⟨K,hK,hsort⟩ := aks_record_sort AKSSorting.Core.aks_sorting_network_log_depth
  obtain ⟨E,hE,hex⟩ := expander_integral SATotalCoeffLB.L15.lossless_expander_exists
  refine ⟨2*maskConstant K E+16,3,by omega,by decide,?_⟩
  intro h q hh
  obtain ⟨d,hd,he⟩ := unbounded_mask K E h hsort hE hh hex q
  have hclog : Nat.clog 2 (2^h) = h := Nat.clog_pow 2 h (by decide)
  let f : Fin (q*h) → Fin (2^h+q*Nat.clog 2 (2^h)) :=
    fun j => Fin.natAdd (2^h) (Fin.cast (congrArg (q*·) hclog.symm) j)
  let c := compose (wireCircuit f) d
  refine ⟨c,?_,?_⟩
  · simp [c,compose_size]
    exact hd
  · intro x i j
    change asZ2 (c.eval (selectInput x i) j) = _
    rw [show c.eval (selectInput x i) = d.eval ((selectInput x i) ∘ f) by
      simp [c,compose_eval]]
    have hinput : selectInput x i ∘ f =
        flattenRows (fun p : Fin q => natToBits h (i p).val) := by
      have hslice : (fun z : Fin (q*Nat.clog 2 (2^h)) =>
          selectInput x i (Fin.natAdd (2^h) z)) =
          flattenRows (fun p : Fin q => natToBits (Nat.clog 2 (2^h)) (i p).val) := by
        funext z
        exact list_query_slice x (fun p => natToBits (Nat.clog 2 (2^h)) (i p).val) z
      have hf : selectInput x i ∘ f =
          (flattenRows (fun p : Fin q => natToBits (Nat.clog 2 (2^h)) (i p).val)) ∘
            Fin.cast (congrArg (q*·) hclog.symm) := by
        funext z
        exact congrFun hslice (Fin.cast (congrArg (q*·) hclog.symm) z)
      rw [hf]
      exact flatten_cast hclog (fun w p => natToBits w (i p).val)
    rw [hinput,he]
    apply Finset.sum_congr rfl
    intro k _
    rw [row_flatten]
    have hn : bitNat (natToBits h (i k).val) = (i k).val := by
      change bitsToNat (natToBits h (i k).val) = (i k).val
      rw [← bitsEquivFin_apply,natToBits,Equiv.apply_symm_apply]
      exact Nat.mod_eq_of_lt (i k).isLt
    rw [hn]
    by_cases hk : i k = j
    · simp [hk]
    · have hh' : (i k).val ≠ j.val := fun h => hk (Fin.ext h)
      simp [hk,hh']
