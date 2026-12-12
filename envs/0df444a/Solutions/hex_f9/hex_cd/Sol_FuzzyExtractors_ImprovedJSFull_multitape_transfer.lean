-- Prove2me | solution 1 for FuzzyExtractors.ImprovedJSFull.multitape_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T02:25:09.901057+00:00
-- url     : https://prove2.me/submissions/3c4eb1d2-ce03-48a9-ac2e-377ef11e343b

import Mathlib
import Definitions.hex_20.hex_7e.Def_FuzzyExtractors_ImprovedJSFull_Refinement
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_50.hex_99.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Deterministic

open FuzzyExtractors.ImprovedJSFull
namespace FuzzyAsm
set_option autoImplicit false

abbrev Sym := Option Bool
abbrev Mem := Fin 3 → List Sym

inductive Cmd (X : Type) where
  | goto (x : X)
  | read (i : Fin 3) (f : Sym → X)
  | push (i : Fin 3) (s : Sym) (x : X)
  | pop (i : Fin 3) (x : X)

variable {X Y Z : Type}

def Cmd.map (f : X → Y) : Cmd X → Cmd Y
  | .goto x => .goto (f x)
  | .read i g => .read i (f ∘ g)
  | .push i b x => .push i b (f x)
  | .pop i x => .pop i (f x)

def Cmd.exec (m : Mem) : Cmd X → X × Mem × ℕ
  | .goto x => (x, m, 1)
  | .read i f => (f (m i).head?.join, m, 1)
  | .push i b x => (x, Function.update m i (b :: m i), 2)
  | .pop i x => (x, Function.update m i (m i).tail, 1)

structure Code (α : Type) where
  Q : Type
  fin : Finite Q
  start : Q
  instr : Q → Cmd (Q ⊕ α)

attribute [instance] Code.fin

variable {α β : Type}
inductive Path (A : Code α) : A.Q ⊕ α → Mem → A.Q ⊕ α → Mem → ℕ → Prop where
  | refl {q m} : Path A q m q m 0
  | step {q : A.Q} {m r n t} (h : (A.instr q).exec m = (r,n,t)) :
      Path A (.inl q) m r n t
  | trans {q m r n p l t u} (h : Path A q m r n t) (g : Path A r n p l u) :
      Path A q m p l (t+u)

def Runs (A : Code α) (m : Mem) (x : α) (n : Mem) (t : ℕ) : Prop :=
  Path A (.inl A.start) m (.inr x) n t

lemma Path.map {A : Code α} {B : Code β} (f : A.Q ⊕ α → B.Q ⊕ β)
    (g : A.Q → B.Q) (h : ∀ q, f (.inl q) = .inl (g q))
    (hi : ∀ q, B.instr (g q) = (A.instr q).map f)
    {m n p q t} (r : Path A p m q n t) : Path B (f p) m (f q) n t := by
  induction r with
  | refl => exact .refl
  | step he =>
    rw [h]
    apply Path.step
    rw [hi]
    generalize A.instr _ = a at he ⊢
    cases a <;> simp [Cmd.exec,Cmd.map] at * <;> grind
  | trans _ _ ih jh => exact ih.trans jh

def Code.ret (x : α) : Code α := ⟨Unit, inferInstance, (), fun _ => .goto (.inr x)⟩
def read (i : Fin 3) : Code Sym := ⟨Unit, inferInstance, (), fun _ => .read i .inr⟩
def push (i : Fin 3) (b : Sym) : Code Unit :=
  ⟨Unit, inferInstance, (), fun _ => .push i b (.inr ())⟩
def pop (i : Fin 3) : Code Unit := ⟨Unit, inferInstance, (), fun _ => .pop i (.inr ())⟩

section Bind
variable [Finite α] (A : Code α) (K : α → Code β)
def Code.bind (A : Code α) (K : α → Code β) : Code β where
  Q := A.Q ⊕ Σ a, (K a).Q
  fin := inferInstance
  start := .inl A.start
  instr
    | .inl q => (A.instr q).map (fun
      | .inl p => .inl (.inl p)
      | .inr a => .inl (.inr ⟨a, (K a).start⟩))
    | .inr ⟨a,q⟩ => ((K a).instr q).map (fun
      | .inl p => .inl (.inr ⟨a,p⟩)
      | .inr b => .inr b)

lemma Runs.bind {A : Code α} {K : α → Code β} {m n l x y t u}
    (h : Runs A m x n t) (g : Runs (K x) n y l u) :
    Runs (A.bind K) m y l (t+u) := by
  have p := Path.map (B := A.bind K)
    (fun | .inl q => .inl (.inl q) | .inr a => .inl (.inr ⟨a, (K a).start⟩))
    Sum.inl (fun _ => rfl) (fun _ => rfl) h
  have r := Path.map (B := A.bind K)
    (fun | .inl q => .inl (.inr ⟨x,q⟩) | .inr b => .inr b)
    (fun q => .inr ⟨x,q⟩) (fun _ => rfl) (fun _ => rfl) g
  exact p.trans r

end Bind

section Loop
variable [Finite α] (body : α → Code (α ⊕ β))

def loop (a : α) : Code β where
  Q := Σ a, (body a).Q
  fin := inferInstance
  start := ⟨a, (body a).start⟩
  instr
    | ⟨x,q⟩ => ((body x).instr q).map (fun
      | .inl p => .inl ⟨x,p⟩
      | .inr (.inl y) => .inl ⟨y,(body y).start⟩
      | .inr (.inr b) => .inr b)

lemma loop_exit {x m n y t}
    (h : Runs (body x) m (.inr y) n t) : Runs (loop body x) m y n t := by
  exact Path.map (B := loop body x)
    (fun | .inl p => .inl ⟨x,p⟩
         | .inr (.inl b) => .inl ⟨b,(body b).start⟩
         | .inr (.inr b) => .inr b)
    (fun q => ⟨x,q⟩) (fun _ => rfl) (fun _ => rfl) h

lemma loop_step {x z m n l y t u}
    (h : Runs (body x) m (.inl z) n t) (g : Runs (loop body z) n y l u) :
    Runs (loop body x) m y l (t+u) := by
  have p := Path.map (B := loop body x)
    (fun | .inl p => .inl ⟨x,p⟩
         | .inr (.inl b) => .inl ⟨b,(body b).start⟩
         | .inr (.inr b) => .inr b)
    (fun q => ⟨x,q⟩) (fun _ => rfl) (fun _ => rfl) h
  have r := Path.map (B := loop body x) (A := loop body z)
    id id (fun _ => rfl) (fun q => by change ((loop body x).instr q) = ((loop body x).instr q).map id; cases ((loop body x).instr q) <;> rfl) g
  exact p.trans r
end Loop

open Turing
noncomputable section
variable (A : Code Unit)
local instance : Fintype A.Q := Fintype.ofFinite A.Q

def idx := Fintype.equivFin (A.Q ⊕ Unit)
def addr (s : A.Q ⊕ Unit) : ℕ := 2 * (idx A s).val + 1

def main : A.Q ⊕ Unit → Instruction
  | .inr _ => .halt
  | .inl q => match A.instr q with
    | .goto x => .read 0 (addr A x) (addr A x) (addr A x)
    | .read i f => .read i (addr A (f none)) (addr A (f (some false))) (addr A (f (some true)))
    | .pop i x => .move i .right (addr A x)
    | .push i _ _ => .move i .left (addr A (.inl q) + 1)

def aux : A.Q ⊕ Unit → Instruction
  | .inr _ => .halt
  | .inl q => match A.instr q with
    | .push i b x => .write i b (addr A x)
    | _ => .halt

def atPc (i : ℕ) : Instruction :=
  if i = 0 then
    let j := addr A (.inl A.start)
    .read 0 j j j
  else if hi : (i-1)/2 < Fintype.card (A.Q ⊕ Unit) then
    let q := (idx A).symm ⟨(i-1)/2,hi⟩
    if i % 2 = 1 then main A q else aux A q
  else .halt

def compile : Program :=
  List.ofFn fun i : Fin (2 * Fintype.card (A.Q ⊕ Unit) + 1) => atPc A i.val

theorem compiled_det : Deterministic (compile A) := by
  intro i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  suffices hp : ∀ a b, atPc A j ≠ .coin a b by
    generalize atPc A j = x at hp ⊢
    cases x <;> simp_all
  intro a b
  unfold atPc
  split
  · simp
  split
  · dsimp only
    split
    · unfold main
      split
      · simp
      · split <;> simp
    · unfold aux
      split
      · simp
      · split <;> simp
  · simp

theorem lookup (i : ℕ) (hi : i < 2 * Fintype.card (A.Q ⊕ Unit) + 1) :
    (compile A)[i]? = some (atPc A i) := by
  rw [List.getElem?_eq_getElem (by simpa only [compile,List.length_ofFn] using hi)]
  simp only [compile,List.getElem_ofFn]

theorem lookup_main (q : A.Q ⊕ Unit) :
    (compile A)[addr A q]? = some (main A q) := by
  have hi := (idx A q).isLt
  unfold addr
  rw [lookup A _ (by omega)]
  simp [atPc,-Fintype.card_sum]

theorem lookup_aux (q : A.Q ⊕ Unit) :
    (compile A)[addr A q + 1]? = some (aux A q) := by
  have hi := (idx A q).isLt
  unfold addr
  rw [lookup A _ (by omega)]
  simp [atPc,-Fintype.card_sum, show (2 * (idx A q).val + 1)/2 = (idx A q).val by omega,
    show (2 * (idx A q).val + 1 + 1) % 2 ≠ 1 by omega]

def Sim (c : Configuration) (q : A.Q ⊕ Unit) (m : Mem) : Prop :=
  c.pc = some (addr A q) ∧ ∀ i, (c.tapes i).right₀ = ListBlank.mk (m i)

lemma Sim.head {A : Code Unit} {c q m} (h : Sim A c q m) (i : Fin 3) :
    (c.tapes i).head = (m i).head?.join := by
  have hs := congrArg ListBlank.head (h.2 i)
  rw [Tape.right₀,ListBlank.head_cons,ListBlank.head_mk] at hs
  rw [hs]
  cases m i <;> rfl

lemma apply_one {q : A.Q} {m n : Mem} {r t} {c : Configuration}
    (h : Sim A c (.inl q) m) (he : (A.instr q).exec m = (r,n,t)) :
    Sim A ((step (compile A) false)^[t] c) r n := by
  cases hh : A.instr q with
  | goto x =>
    simp [hh,Cmd.exec] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    simp only [Function.iterate_one,step,h.1,lookup_main,main,hh]
    cases hs : (c.tapes 0).head with
    | none => exact ⟨rfl,h.2⟩
    | some b => cases b <;> exact ⟨rfl,h.2⟩
  | read i f =>
    simp [hh,Cmd.exec] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    simp only [Function.iterate_one,step,h.1,lookup_main,main,hh,h.head]
    cases (m i).head?.join with
    | none => exact ⟨rfl,h.2⟩
    | some b => cases b <;> exact ⟨rfl,h.2⟩
  | pop i x =>
    simp [hh,Cmd.exec] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    simp only [Function.iterate_one,step,h.1,lookup_main,main,hh]
    refine ⟨rfl, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      rw [← Tape.mk'_left_right₀ (c.tapes i), Tape.move_right_mk', Tape.mk'_right₀, h.2,
        ListBlank.tail_mk]
    · simp [hj,h.2]
  | push i b x =>
    simp [hh,Cmd.exec] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,step,h.1,lookup_main,
      main,hh,lookup_aux,aux,Function.update_self]
    refine ⟨rfl, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      rw [← Tape.mk'_left_right₀ (c.tapes i), Tape.move_left_mk',Tape.write_mk',
        Tape.mk'_right₀,ListBlank.tail_cons,h.2,ListBlank.cons_mk]
    · simp [hj,h.2]

lemma simulate_path {q m r n t} (p : Path A q m r n t) {c} (h : Sim A c q m) :
    Sim A ((step (compile A) false)^[t] c) r n := by
  induction p generalizing c with
  | refl => exact h
  | step he => exact apply_one A h he
  | trans _ _ ih jh => rw [Nat.add_comm,Function.iterate_add_apply]; exact jh (ih h)

def init (xs : Bits) : Mem := fun i => if i = 0 then xs.map some else []

lemma sim_init (xs : Bits) :
    Sim A (step (compile A) false (initial xs)) (.inl A.start) (init xs) := by
  simp only [step,initial,lookup A 0 (by omega), atPc, if_true]
  constructor
  · simp only
    cases xs with
    | nil => rfl
    | cons b l => cases b <;> rfl
  · intro i
    simp [init,Tape.mk₁,Tape.mk₂]

lemma out_eq (l : Bits) (t : ℕ) (ht : l.length ≤ t) :
    ((List.ofFn fun i : Fin t => (l.map some).getI i.val).takeWhile
    Option.isSome).filterMap id = l := by
  induction l generalizing t with
  | nil =>
    cases t with
    | zero => simp
    | succ t => rw [List.ofFn_succ]; rfl
  | cons a l ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      simp only [List.ofFn_succ, List.map_cons, Fin.val_zero, List.getI_cons_zero, Fin.val_succ,
        List.getI_cons_succ,List.takeWhile_cons,Option.isSome_some,if_true,List.filterMap_cons,
        id_eq]
      exact congrArg (a :: ·) (ih t (by simpa using ht))

lemma out_len {q m r n t} (p : Path A q m r n t) :
    (n 1).length ≤ (m 1).length + t := by
  induction p with
  | refl => omega
  | step he =>
    generalize A.instr _ = a at he
    cases a <;> simp [Cmd.exec] at he <;> rcases he with ⟨rfl,rfl,rfl⟩ <;>
      simp [Function.update_apply] <;> split <;> simp_all; omega
  | trans _ _ ih jh => omega

lemma finish {xs ys : Bits} {n t}
    (p : Runs A (init xs) () n t) (ho : n 1 = ys.map some) :
    firstHalt (compile A) xs (fun _ => false) (t+2) ∧
    readOutput (run (compile A) xs (fun _ => false) (t+2)) (t+2) = ys := by
  let r := run (compile A) xs (fun _ => false)
  have hr (i : ℕ) : r (i+1) = (step (compile A) false)^[i] (step (compile A) false (initial xs)) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',← ih]; rfl
  have hf : Sim A (r (t+1)) (.inr ()) n := hr t ▸ simulate_path A p (sim_init A xs)
  have hl : r (t+2) = ⟨none,(r (t+1)).tapes⟩ := by
    change step _ _ (r (t+1)) = _
    simp [step,hf.1,lookup_main,main]
  have hne : ∀ j < t+2, (r j).pc ≠ none := by
    intro j hj hh
    have eq : r (t+1) = r j := by
      have hh' : ∀ i ≥ j, r i = r j := by
        intro i hi
        induction i,hi using Nat.le_induction with
        | base => rfl
        | succ i _ ih =>
          change step _ _ (r i) = _
          rw [ih]
          simp [step,hh]
      exact hh' _ (by omega)
    have hpc := hf.1
    rw [eq,hh] at hpc
    contradiction
  refine ⟨⟨congrArg Configuration.pc hl,hne⟩, ?_⟩
  have hlen := out_len A p
  rw [ho,List.length_map] at hlen
  change ys.length ≤ 0 + t at hlen
  change readOutput (r (t+2)) _ = _
  rw [hl]
  simp only [readOutput,hf.2,ho,ListBlank.nth_mk]
  exact out_eq _ _ (by omega)

end

def Fits (A : Code α) (m : Mem) (x : α) (n : Mem) (t : ℕ) : Prop :=
  ∃ j, Runs A m x n j ∧ j ≤ t

lemma Fits.weaken {A : Code α} {m x n t u} (h : Fits A m x n t) (hle : t ≤ u) :
    Fits A m x n u := by
  obtain ⟨j,hj,hb⟩ := h
  exact ⟨j,hj,hb.trans hle⟩

lemma Fits.bind [Finite α] {A : Code α} {K : α → Code β} {m n l x y t u}
    (h : Fits A m x n t) (g : Fits (K x) n y l u) :
    Fits (A.bind K) m y l (t+u) := by
  obtain ⟨j,hj,hb⟩ := h
  obtain ⟨k,hk,hc⟩ := g
  exact ⟨j+k,hj.bind hk,Nat.add_le_add hb hc⟩

lemma Fits.exit [Finite α] {body : α → Code (α ⊕ β)} {x m n y t}
    (h : Fits (body x) m (.inr y) n t) : Fits (loop body x) m y n t := by
  obtain ⟨j,hj,hb⟩ := h
  exact ⟨j,loop_exit body hj,hb⟩

lemma Fits.again [Finite α] {body : α → Code (α ⊕ β)} {x z m n l y t u}
    (h : Fits (body x) m (.inl z) n t) (g : Fits (loop body z) n y l u) :
    Fits (loop body x) m y l (t+u) := by
  obtain ⟨j,hj,hb⟩ := h
  obtain ⟨k,hk,hc⟩ := g
  exact ⟨j+k,loop_step body hj hk,Nat.add_le_add hb hc⟩

lemma Fits.ret (m : Mem) (x : α) : Fits (Code.ret x) m x m 1 :=
  ⟨1, Path.step rfl,le_rfl⟩

def box (x y z : Bits) : Mem := ![x.map some,z.map some,y.map some]

lemma read0 (x y z : Bits) : Fits (read 0) (box x y z) x.head? (box x y z) 1 := by
  cases x <;> exact ⟨1,Path.step rfl,le_rfl⟩
lemma read1 (x y z : Bits) : Fits (read 2) (box x y z) y.head? (box x y z) 1 := by
  cases y <;> exact ⟨1,Path.step rfl,le_rfl⟩
lemma read2 (x y z : Bits) : Fits (read 1) (box x y z) z.head? (box x y z) 1 := by
  cases z <;> exact ⟨1,Path.step rfl,le_rfl⟩
lemma push0 (b : Bool) (x y z : Bits) :
    Fits (push 0 (some b)) (box x y z) () (box (b::x) y z) 2 := by
  refine ⟨2,Path.step ?_,le_rfl⟩
  simp only [push,Cmd.exec,Prod.mk.injEq,and_true,true_and]
  funext i
  fin_cases i <;> rfl
lemma pop0 (b : Bool) (x y z : Bits) :
    Fits (pop 0) (box (b::x) y z) () (box x y z) 1 := by
  refine ⟨1,Path.step ?_,le_rfl⟩
  simp only [pop,Cmd.exec,Prod.mk.injEq,and_true,true_and]
  funext i
  fin_cases i <;> rfl
lemma push1 (b : Bool) (x y z : Bits) :
    Fits (push 2 (some b)) (box x y z) () (box x (b::y) z) 2 := by
  refine ⟨2,Path.step ?_,le_rfl⟩
  simp only [push,Cmd.exec,Prod.mk.injEq,and_true,true_and]
  funext i
  fin_cases i <;> rfl
lemma pop1 (b : Bool) (x y z : Bits) :
    Fits (pop 2) (box x (b::y) z) () (box x y z) 1 := by
  refine ⟨1,Path.step ?_,le_rfl⟩
  simp only [pop,Cmd.exec,Prod.mk.injEq,and_true,true_and]
  funext i
  fin_cases i <;> rfl
lemma push2 (b : Bool) (x y z : Bits) :
    Fits (push 1 (some b)) (box x y z) () (box x y (b::z)) 2 := by
  refine ⟨2,Path.step ?_,le_rfl⟩
  simp only [push,Cmd.exec,Prod.mk.injEq,and_true,true_and]
  funext i
  fin_cases i <;> rfl
lemma pop2 (b : Bool) (x y z : Bits) :
    Fits (pop 1) (box x y (b::z)) () (box x y z) 1 := by
  refine ⟨1,Path.step ?_,le_rfl⟩
  simp only [pop,Cmd.exec,Prod.mk.injEq,and_true,true_and]
  funext i
  fin_cases i <;> rfl

def revBody (i j : Fin 3) (_ : Unit) : Code (Unit ⊕ Unit) :=
  (read i).bind fun
    | none => Code.ret (.inr ())
    | some b => (pop i).bind fun _ => (push j (some b)).bind fun _ => Code.ret (.inl ())

def rev (i j : Fin 3) : Code Unit := loop (revBody i j) ()
lemma rev02 (x y z : Bits) :
    Fits (rev 0 1) (box x y z) () (box [] y (x.reverse ++ z)) (5*x.length+2) := by
  induction x generalizing z with
  | nil =>
    apply Fits.exit
    apply Fits.bind (u := 1) (t := 1) (read0 _ _ _)
    exact Fits.ret _ _
  | cons a x ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    apply Fits.weaken
    · apply Fits.again (z := ())
      · apply Fits.bind (read0 _ _ _)
        apply Fits.bind (pop0 a x y z)
        apply Fits.bind (push2 a x y z)
        exact Fits.ret _ _
      · exact ih (a::z)
    · omega
lemma rev20 (x y z : Bits) :
    Fits (rev 1 0) (box x y z) () (box (z.reverse ++ x) y []) (5*z.length+2) := by
  induction z generalizing x with
  | nil =>
    apply Fits.exit
    apply Fits.bind (u := 1) (t := 1) (read2 _ _ _)
    exact Fits.ret _ _
  | cons a z ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    apply Fits.weaken
    · apply Fits.again (z := ())
      · apply Fits.bind (read2 _ _ _)
        apply Fits.bind (pop2 a x y z)
        apply Fits.bind (push0 a x y z)
        exact Fits.ret _ _
      · exact ih (a::x)
    · omega
lemma rev12 (x y z : Bits) :
    Fits (rev 2 1) (box x y z) () (box x [] (y.reverse ++ z)) (5*y.length+2) := by
  induction y generalizing z with
  | nil =>
    apply Fits.exit
    apply Fits.bind (u := 1) (t := 1) (read1 _ _ _)
    exact Fits.ret _ _
  | cons a y ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    apply Fits.weaken
    · apply Fits.again (z := ())
      · apply Fits.bind (read1 _ _ _)
        apply Fits.bind (pop1 a x y z)
        apply Fits.bind (push2 a x y z)
        exact Fits.ret _ _
      · exact ih (a::z)
    · omega
lemma rev21 (x y z : Bits) :
    Fits (rev 1 2) (box x y z) () (box x (z.reverse ++ y) []) (5*z.length+2) := by
  induction z generalizing y with
  | nil =>
    apply Fits.exit
    apply Fits.bind (u := 1) (t := 1) (read2 _ _ _)
    exact Fits.ret _ _
  | cons a z ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    apply Fits.weaken
    · apply Fits.again (z := ())
      · apply Fits.bind (read2 _ _ _)
        apply Fits.bind (pop2 a x y z)
        apply Fits.bind (push1 a x y z)
        exact Fits.ret _ _
      · exact ih (a::y)
    · omega

abbrev Stack := List Sym

def cells (s : Sym) : Bits := [true, s.isSome, s.getD false]
def enc (w : Stack) : Bits := w.flatMap cells ++ [false]

def get : Code (Option Sym) :=
  (read 0).bind fun b =>
    (pop 0).bind fun _ =>
    if b = some true then
      (read 0).bind fun c => (pop 0).bind fun _ =>
      (read 0).bind fun d => (pop 0).bind fun _ =>
      Code.ret (some (if c = some true then d else none))
    else Code.ret none

lemma get_nil (x y z : Bits) :
    Fits get (box (false :: x) y z) none (box x y z) 3 := by
  apply Fits.bind (u := 2) (read0 _ _ _)
  apply Fits.bind (u := 1) (pop0 false x y z)
  exact Fits.ret _ _

lemma get_cons (a : Sym) (x y z : Bits) :
    Fits get (box (cells a ++ x) y z) (some a) (box x y z) 7 := by
  apply Fits.bind (u := 6) (read0 _ _ _)
  apply Fits.bind (u := 5) (pop0 true _ _ _)
  apply Fits.bind (u := 4) (read0 _ _ _)
  apply Fits.bind (u := 3) (pop0 a.isSome _ _ _)
  apply Fits.bind (u := 2) (read0 _ _ _)
  apply Fits.bind (u := 1) (pop0 (a.getD false) _ _ _)
  cases a <;> exact Fits.ret _ _

def put (a : Sym) : Code Unit :=
  (push 1 (some true)).bind fun _ => (push 1 (some a.isSome)).bind fun _ =>
    push 1 (some (a.getD false))

lemma put_ok (a : Sym) (x y z : Bits) :
    Fits (put a) (box x y z) () (box x y ((cells a).reverse ++ z)) 6 := by
  apply Fits.bind (u := 4) (push2 _ _ _ _)
  apply Fits.bind (u := 2) (push2 _ _ _ _)
  exact push2 _ _ _ _

def puts : Stack → Code Unit
  | [] => Code.ret ()
  | a :: w => (put a).bind fun _ => puts w

lemma puts_ok (w : Stack) (x y z : Bits) :
    Fits (puts w) (box x y z) () (box x y ((w.flatMap cells).reverse ++ z)) (6*w.length+1) := by
  induction w generalizing z with
  | nil => exact Fits.ret _ _
  | cons a w ih =>
    simp only [puts,List.flatMap_cons,List.reverse_append,List.append_assoc,List.length_cons]
    apply Fits.weaken
    · apply Fits.bind (put_ok a _ _ _)
      exact ih _
    · omega

def tailBody (_ : Unit) : Code (Unit ⊕ Unit) :=
  get.bind fun
    | none => (push 1 (some false)).bind fun _ => Code.ret (.inr ())
    | some a => (put a).bind fun _ => Code.ret (.inl ())

lemma tail_ok (w : Stack) (x y z : Bits) :
    Fits (loop tailBody ()) (box (enc w ++ x) y z) () (box x y ((enc w).reverse ++ z))
      (14*w.length+6) := by
  induction w generalizing z with
  | nil =>
    apply Fits.exit
    apply Fits.bind (u := 3) (get_nil _ _ _)
    apply Fits.bind (u := 1) (push2 false _ _ _)
    exact Fits.ret _ _
  | cons a w ih =>
    have e : enc (a::w) = cells a ++ enc w := by simp [enc]
    rw [e,List.reverse_append,List.append_assoc,List.append_assoc,List.length_cons]
    apply Fits.weaken
    · apply Fits.again (z := ())
      · apply Fits.bind (get_cons a _ _ _)
        apply Fits.bind (put_ok a _ _ _)
        exact Fits.ret _ _
      · exact ih _
    · omega

structure Act where
  front : Stack
  cut : Bool

def idle : Act := ⟨[],false⟩
def Act.apply (a : Act) (w : Stack) : Stack := a.front ++ if a.cut then w.tail else w

def scan (a : Act) : Code (Option Sym) :=
  get.bind fun s =>
    (puts a.front).bind fun _ =>
      match s with
      | none => (push 1 (some false)).bind fun _ => Code.ret none
      | some b => (if a.cut then Code.ret () else put b).bind fun _ =>
        (loop tailBody ()).bind fun _ => Code.ret (some b)

lemma enc_front (p w : Stack) : enc (p ++ w) = p.flatMap cells ++ enc w := by simp [enc]

lemma scan_ok (a : Act) (w : Stack) (x y z : Bits) :
    Fits (scan a) (box (enc w ++ x) y z) w.head?
      (box x y ((enc (a.apply w)).reverse ++ z)) (14*w.length+6*a.front.length+16) := by
  rw [Act.apply,enc_front,List.reverse_append,List.append_assoc]
  cases w with
  | nil =>
    apply Fits.weaken
    · apply Fits.bind (get_nil _ _ _)
      apply Fits.bind (puts_ok a.front _ _ _)
      apply Fits.bind (push2 false _ _ _)
      simp only [List.tail_nil,ite_self]
      exact Fits.ret _ _
    · omega
  | cons b w =>
    have e : enc (b::w) = cells b ++ enc w := by simp [enc]
    rw [e, List.append_assoc]
    apply Fits.weaken
    · apply Fits.bind (get_cons b _ _ _)
      apply Fits.bind (puts_ok a.front _ _ _)
      apply Fits.weaken (t := 6+14*w.length+6+1)
      · by_cases hc : a.cut = true
        · simp only [hc,if_true,List.tail_cons]
          apply Fits.weaken
          · apply Fits.bind (Fits.ret _ _)
            apply Fits.bind (tail_ok w _ _ _)
            exact Fits.ret _ _
          · omega
        · simp only [hc, Bool.false_eq_true,if_false,e,List.reverse_append,List.append_assoc]
          apply Fits.weaken
          · apply Fits.bind (put_ok b _ _ _)
            apply Fits.bind (tail_ok w _ _ _)
            exact Fits.ret _ _
          · omega
      · exact le_rfl
    · simp only [List.length_cons]; omega

abbrev Bank (n : ℕ) := Fin n → Stack
abbrev Moves (n : ℕ) := Fin n → Act
abbrev Heads (n : ℕ) := Fin n → Option Sym

def bank {n : ℕ} (v : Bank n) := (List.ofFn v).flatMap enc
def tops {n : ℕ} (v : Bank n) : Heads n := fun i => (v i).head?
def after {n : ℕ} (a : Moves n) (v : Bank n) : Bank n := fun i => (a i).apply (v i)

def sweep : (n : ℕ) → Moves n → Code (Heads n)
  | 0, _ => Code.ret Fin.elim0
  | n+1,a => (scan (a 0)).bind fun s =>
    (sweep n (fun i => a i.succ)).bind fun ss => Code.ret (Fin.cons s ss)

lemma sweep_ok {n : ℕ} (a : Moves n) (v : Bank n) (x y z : Bits) (k : ℕ)
    (hv : ∀ i, (v i).length ≤ k) (ha : ∀ i, (a i).front.length ≤ 2) :
    Fits (sweep n a) (box (bank v ++ x) y z) (tops v)
      (box x y ((bank (after a v)).reverse ++ z)) (n*(14*k+29)+1) := by
  induction n generalizing z with
  | zero =>
    have ht : tops v = Fin.elim0 := by funext i; exact i.elim0
    simp only [ht, Nat.zero_mul, zero_add]
    exact Fits.ret _ _
  | succ n ih =>
    let v' : Bank n := fun i => v i.succ
    let a' : Moves n := fun i => a i.succ
    have he {u : Bank (n+1)} : bank u = enc (u 0) ++ bank (fun i : Fin n => u i.succ) := by
      rw [bank,List.ofFn_succ,List.flatMap_cons]; rfl
    rw [he,he,List.reverse_append,List.append_assoc,List.append_assoc]
    apply Fits.weaken
    · rw [sweep]
      apply Fits.bind (scan_ok (a 0) (v 0) _ _ _)
      apply Fits.bind (ih a' v' _ (fun i => hv i.succ) (fun i => ha i.succ))
      have ht : tops v = Fin.cons (v 0).head? (tops v') := by
        funext i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j; rw [Fin.cons_succ]; rfl
      rw [ht]
      exact Fits.ret _ _
    · rw [Nat.succ_mul n]
      have := hv 0
      have := ha 0
      omega

lemma bank_cons {n : ℕ} (w : Stack) (v : Bank n) :
    bank (Fin.cons w v) = enc w ++ bank v := by
  simp [bank,List.ofFn_succ]

lemma enc_len (w : Stack) : (enc w).length = 3*w.length+1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have he : enc (a::w) = cells a ++ enc w := by simp [enc]
    rw [he,List.length_append,ih,List.length_cons]
    change 3 + _ = _
    omega

lemma bank_len {n : ℕ} (v : Bank n) (k : ℕ) (hv : ∀ i, (v i).length ≤ k) :
    (bank v).length ≤ n*(3*k+1) := by
  induction n with
  | zero => simp [bank]
  | succ n ih =>
    rw [bank,List.ofFn_succ,List.flatMap_cons,List.length_append,enc_len,Nat.succ_mul n]
    exact (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (hv 0)) 1)
      (ih (fun i => v i.succ) (fun i => hv _))).trans (by omega)

def pass {n : ℕ} (a : Moves n) : Code (Heads n) :=
  (sweep n a).bind fun h => (rev 1 0).bind fun _ => Code.ret h

lemma pass_ok {n : ℕ} (a : Moves n) (v : Bank n) (y : Bits) (k : ℕ)
    (hv : ∀ i, (v i).length ≤ k) (ha : ∀ i, (a i).front.length ≤ 2) :
    Fits (pass a) (box (bank v) y []) (tops v) (box (bank (after a v)) y []) (n*(29*k+64)+4) := by
  have hb := bank_len (after a v) (k+2) (fun i => by
    simp only [after,Act.apply,List.length_append]
    have h := hv i
    have hh := ha i
    split <;> simp <;> omega)
  have hs := sweep_ok a v [] y [] k hv ha
  simp only [List.append_nil] at hs
  apply Fits.weaken
  · apply Fits.bind hs
    apply Fits.bind (rev20 _ _ _)
    rw [List.reverse_reverse,List.append_nil]
    exact Fits.ret _ _
  · rw [List.length_reverse]
    nlinarith

def readAll (n : ℕ) := pass (n := n) (fun _ => idle)
lemma readAll_ok {n : ℕ} (v : Bank n) (y : Bits) (k : ℕ)
    (hv : ∀ i, (v i).length ≤ k) :
    Fits (readAll n) (box (bank v) y []) (tops v) (box (bank v) y []) (n*(29*k+64)+4) :=
  pass_ok (fun _ => idle) v y k hv (fun _ => by decide)

def loadBody (_ : Unit) : Code (Unit ⊕ Unit) :=
  (read 0).bind fun
    | none => (push 1 (some false)).bind fun _ => Code.ret (.inr ())
    | some b => (pop 0).bind fun _ => (put (some b)).bind fun _ => Code.ret (.inl ())

lemma loadBody_ok (x y z : Bits) :
    Fits (loop loadBody ()) (box x y z) ()
      (box [] y ((enc (x.map some)).reverse ++ z)) (9*x.length+4) := by
  induction x generalizing z with
  | nil =>
    apply Fits.exit
    apply Fits.bind (u := 3) (read0 _ _ _)
    apply Fits.bind (u := 1) (push2 false _ _ _)
    exact Fits.ret _ _
  | cons b x ih =>
    have he : enc ((b::x).map some) = cells (some b) ++ enc (x.map some) := by simp [enc]
    rw [he,List.reverse_append,List.append_assoc,List.length_cons]
    apply Fits.weaken
    · apply Fits.again (z := ())
      · apply Fits.bind (read0 _ _ _)
        apply Fits.bind (pop0 b x y z)
        apply Fits.bind (put_ok _ _ _ _)
        exact Fits.ret _ _
      · exact ih _
    · omega

def seed {n : ℕ} (x : Bits) : Bank (n+2) :=
  Fin.cons (x.map some) (Fin.cons [none] (fun _ => []))

def prepend2 : Bits → Code Unit
  | [] => Code.ret ()
  | b::xs => (prepend2 xs).bind fun _ => push 1 (some b)

lemma prepend2_ok (w x y z : Bits) :
    Fits (prepend2 w) (box x y z) () (box x y (w++z)) (2*w.length+1) := by
  induction w with
  | nil => exact Fits.ret _ _
  | cons b w ih =>
    apply Fits.weaken
    · apply Fits.bind ih
      exact push2 _ _ _ _
    · simp; omega

def setup (n : ℕ) : Code Unit :=
  (loop loadBody ()).bind fun _ =>
    (prepend2 (bank (n := n+1) (Fin.cons [none] (fun _ => []))).reverse).bind fun _ => rev 1 0

lemma setup_ok (n : ℕ) (x : Bits) :
    Fits (setup n) (init x) () (box (bank (seed (n := n) x)) [] []) (24*x.length+30*n+40) := by
  have h0 : init x = box x [] [] := by funext i; fin_cases i <;> rfl
  rw [h0,seed,bank_cons]
  apply Fits.weaken
  · apply Fits.bind (loadBody_ok _ _ _)
    apply Fits.bind (prepend2_ok _ _ _ _)
    have hr := rev20 [] [] ((bank (n := n+1) (Fin.cons [none] (fun _ => []))).reverse ++
        ((enc (x.map some)).reverse ++ []))
    simp only [List.reverse_append,List.reverse_reverse,List.append_nil] at hr ⊢
    exact hr
  · have hl := bank_len (n := n+1) (Fin.cons [none] (fun _ => [])) 1 (by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp)
    simp only [List.length_reverse,List.length_append,enc_len,List.length_map]
    omega

def consA (a : Sym) : Act := ⟨[a],false⟩
def popA : Act := ⟨[],true⟩

def inR (u : Bits) (p : Fin (u.length+2)) : Stack := (none :: u.map some).drop p.val
def inL (u : Bits) (p : Fin (u.length+2)) : Stack := ((none :: u.map some).take p.val).reverse

def moveR (d : SignType) (r l : Option Sym) : Act :=
  match d with
  | .zero => idle
  | .neg => match l with | none => idle | some a => consA a
  | .pos => match r with | none => idle | some _ => popA

def moveL (d : SignType) (r l : Option Sym) : Act :=
  match d with
  | .zero => idle
  | .neg => match l with | none => idle | some _ => popA
  | .pos => match r with | none => idle | some a => consA a

lemma inputMove (u : Bits) (p : Fin (u.length+2)) (d : SignType) :
    let r := inR u p
    let l := inL u p
    (moveR d r.head? l.head?).apply r = inR u (moveInputPos p d) ∧
    (moveL d r.head? l.head?).apply l = inL u (moveInputPos p d) := by
  dsimp only
  let w : Stack := none :: u.map some
  have hw : w.length = u.length+1 := by simp [w]
  cases d with
  | zero =>
    rw [show SignType.zero = 0 from rfl,moveInputPos_zero]
    exact ⟨rfl,rfl⟩
  | neg =>
    by_cases h : p = 0
    · subst p
      rw [show SignType.neg = -1 from rfl,moveInputPos_leftBoundary]
      exact ⟨rfl,rfl⟩
    rw [moveInputPos_neg_of_ne_left _ h]
    have hp : p.val ≠ 0 := fun e => h (Fin.ext e)
    have hi : p.val-1 < w.length := by omega
    have e : p.val-1+1 = p.val := by omega
    have he := List.drop_eq_getElem_cons hi
    have ht := List.take_succ_eq_append_getElem hi
    rw [e] at ht he
    unfold inR inL
    simp only [w] at he ht
    rw [he,ht,List.reverse_append]
    exact ⟨rfl,rfl⟩
  | pos =>
    by_cases h : p.val = u.length+1
    · have he : moveInputPos p .pos = p := by
        apply Fin.ext
        change (moveInputPos p 1).val = p.val
        have := val_moveInputPos_eq p (1 : SignType)
        simp [SignType.cast,h] at this
        omega
      rw [he]
      have hr : inR u p = [] := List.drop_eq_nil_of_le (by simp [h])
      rw [hr]
      exact ⟨rfl,rfl⟩
    rw [moveInputPos_pos_of_ne_right _ h]
    have hi : p.val < w.length := by omega
    unfold inR inL
    have ht := List.take_succ_eq_append_getElem hi
    have he := List.drop_eq_getElem_cons hi
    simp only [w] at ht he
    dsimp only
    rw [he,ht,List.reverse_append]
    exact ⟨rfl,rfl⟩

variable {k : ℕ} {Q : Type} {u : Bits}
lemma inHead (c : Turing.Cfg k Bool Q u) :
    (inR u c.inputPos).head?.join = c.inputSymbol := by
  rw [inR,List.head?_drop]
  unfold Cfg.inputSymbol
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    have hpos : c.inputPos.val ≠ 0 := fun he => h (Fin.ext he)
    nth_rw 1 [show c.inputPos.val = c.inputPos.val-1+1 by omega ]
    rw [List.getElem?_cons_succ,
      List.getElem?_map]
    split
    · rw [List.getElem?_eq_none (by omega)]; rfl
    · rw [List.getElem?_eq_getElem (by omega)]; rfl


def wrR (act : Option Sym × SignType) (r l : Option Sym) : Act :=
  let b := act.1.getD r.join
  match act.2 with
  | .zero => ⟨[b],true⟩
  | .neg => ⟨[l.join,b],true⟩
  | .pos => popA

def wrL (act : Option Sym × SignType) (r : Option Sym) : Act :=
  let b := act.1.getD r.join
  match act.2 with
  | .zero => idle
  | .neg => popA
  | .pos => consA b

def ReprTape (t : ℤ → Sym) (j : ℤ) (r l : Stack) : Prop :=
  (∀ i : ℕ, r.getI i = t (j + i)) ∧ (∀ i : ℕ, l.getI i = t (j - 1 - i))

lemma head_eq (w : Stack) : w.head?.join = w.getI 0 := by cases w <;> rfl
lemma tail_eq (w : Stack) (i : ℕ) : w.tail.getI i = w.getI (i+1) := by cases w <;> rfl

lemma workMove (act : Option Sym × SignType) (t : ℤ → Sym) (j : ℤ) (r l : Stack)
    (h : ReprTape t j r l) :
    ReprTape (match act.1 with | none => t | some s => Function.update t j s)
      (j + act.2) ((wrR act r.head? l.head?).apply r) ((wrL act r.head?).apply l) := by
  let t' := match act.1 with | none => t | some s => Function.update t j s
  have hj : act.1.getD r.head?.join = t' j := by
    rw [head_eq]
    have he := h.1 0
    simp at he
    cases act with
    | mk a d => cases a <;> simp [t',he]
  have hne (i : ℤ) (hi : i ≠ j) : t' i = t i := by
    dsimp only [t']
    split <;> simp [hi]
  change ReprTape t' _ _ _
  have hl : l.head?.join = t (j-1) := by simpa only [head_eq,Nat.cast_zero,sub_zero] using h.2 0
  unfold wrR wrL
  dsimp only
  cases hd : act.2 <;>
    simp only [ReprTape,Act.apply,popA,idle,consA,if_true,Bool.false_eq_true,if_false,
      List.nil_append,List.cons_append,hj,hl,SignType.cast] <;>
    constructor <;> intro i <;> rcases i with _|_|i <;>
    simp only [List.getI_cons_zero,List.getI_cons_succ,tail_eq,h.1,h.2,
      Nat.cast_zero,Nat.cast_succ]
  all_goals first | congr 1; omega | rw [hne _ (by omega)]; congr 1; omega

abbrev sz (k : ℕ) := k+k+2
abbrev rW (i : Fin k) : Fin (sz k) := (i.castAdd k).succ.succ
abbrev lW (i : Fin k) : Fin (sz k) := (Fin.natAdd k i).succ.succ
abbrev inpL (k : ℕ) : Fin (sz k) := (0 : Fin (k+k+1)).succ

def Rep (c : Cfg k Bool Q u) (v : Bank (sz k)) : Prop :=
  v 0 = inR u c.inputPos ∧ v (inpL k) = inL u c.inputPos ∧
  ∀ i, ReprTape (c.workTapes i) (c.workTapePos i) (v (rW i)) (v (lW i))

def update (a : Action k Bool Q) (h : Heads (sz k)) : Moves (sz k) :=
  Fin.cons (moveR a.inputTape (h 0) (h (inpL k))) <|
  Fin.cons (moveL a.inputTape (h 0) (h (inpL k))) <|
    Fin.append
      (fun i => wrR (a.workTapes i) (h (rW i)) (h (lW i)))
      (fun i => wrL (a.workTapes i) (h (rW i)))

lemma updateLen (a : Action k Bool Q) (h : Heads (sz k)) (i : Fin (sz k)) :
    ((update a h i).front).length ≤ 2 := by
  unfold update
  refine Fin.cases ?_ ?_ i
  · rw [Fin.cons_zero]; unfold moveR; split <;> first | decide | split <;> simp [idle,popA,consA]
  intro j
  rw [Fin.cons_succ]
  refine Fin.cases ?_ ?_ j
  · rw [Fin.cons_zero]; unfold moveL; split <;> first | decide | split <;> simp [idle,popA,consA]
  intro q
  rw [Fin.cons_succ]
  refine Fin.addCases ?_ ?_ q
  · intro r
    rw [Fin.append_left]
    dsimp only [wrR]
    split <;> simp [popA]
  · intro l
    rw [Fin.append_right]
    dsimp only [wrL]
    split <;> simp [idle,popA,consA]

lemma updateRep (a : Action k Bool Q) {c : Cfg k Bool Q u} {v : Bank (sz k)} (hr : Rep c v) :
    Rep (a.apply c) (after (update a (tops v)) v) := by
  obtain ⟨hR,hL,hw⟩ := hr
  refine ⟨?_,?_,?_⟩
  · simp only [after,update,Fin.cons_zero,tops,hR,hL]
    exact (inputMove u c.inputPos a.inputTape).1
  · simp only [after,update,inpL,Fin.cons_succ,Fin.cons_zero,tops,hR]
    unfold inpL at hL
    rw [hL]
    exact (inputMove u c.inputPos a.inputTape).2
  · intro i
    simp only [after,update,rW,lW,Fin.cons_succ,Fin.append_left,Fin.append_right,tops]
    have he := workMove (a.workTapes i) _ _ _ _ (hw i)
    simp only [Action.apply]
    cases h : (a.workTapes i).1 <;> rw [h] at he <;> exact he

lemma seedRep (q : Q) (u : Bits) : Rep (k := k) (Cfg.init q u) (seed u) := by
  refine ⟨?_,?_,?_⟩
  · simp [seed,inR,Cfg.init]
  · simp [seed,inpL,inL,Cfg.init]
  · intro i
    simp only [seed,rW,lW,Fin.cons_succ]
    constructor <;> intro j <;> rfl

noncomputable def observe (tm : MultiTapeTM k Bool Q) (q : Q) (h : Heads (sz k)) :=
  tm.tr q (h 0).join (fun i => (h (rW i)).join)

lemma observeRep (tm : MultiTapeTM k Bool Q) (q : Q) {c : Cfg k Bool Q u}
    {v : Bank (sz k)} (hr : Rep c v) :
    observe tm q (tops v) = tm.tr q c.inputSymbol c.workTapeSymbols := by
  unfold observe tops
  rw [hr.1, inHead]
  congr 1
  funext i
  rw [head_eq,(hr.2.2 i).1]
  simp [Cfg.workTapeSymbols]

noncomputable section
def emit : Sym → Code Unit
  | none => Code.ret ()
  | some b => push 2 (some b)

lemma emit_ok (b : Sym) (x y : Bits) :
    Fits (emit b) (box x y.reverse []) () (box x (y ++ b.toList).reverse []) 2 := by
  cases b with
  | none =>
    simp only [Option.toList_none,List.append_nil]
    exact (Fits.ret _ _).weaken (by decide)
  | some b =>
    simp only [Option.toList_some,List.reverse_append]
    exact push1 _ _ _ _

variable (tm : MultiTapeTM k Bool Q)
def body : Option Q → Code (Option Q ⊕ Unit)
  | none => Code.ret (.inr ())
  | some q =>
    (readAll (sz k)).bind fun h =>
      let a := observe tm q h
      (pass (update a h)).bind fun _ =>
        (emit a.output).bind fun _ => Code.ret (.inl a.state)

def fuel (k m : ℕ) := 2 * (sz k * (29*m + 64) + 4) + 3

lemma body_ok {c : Cfg k Bool Q u} {v : Bank (sz k)} (hr : Rep c v)
    {q} (hq : c.state = some q) (m : ℕ) (hb : ∀ i, (v i).length ≤ m) :
    ∃ v' : Bank (sz k), Rep (tm.step c) v' ∧
      (∀ i, (v' i).length ≤ m+2) ∧
      Fits (body tm c.state) (box (bank v) c.output.reverse [])
        (.inl (tm.step c).state) (box (bank v') (tm.step c).output.reverse []) (fuel k m) := by
  rw [MultiTapeTM.step_of_state hq,← observeRep tm q hr,hq]
  let a := observe tm q (tops v)
  refine ⟨_, updateRep a hr, ?_, ?_⟩
  · intro i
    simp only [after,Act.apply,List.length_append]
    have hl := updateLen a (tops v) i
    have hv := hb i
    split <;> simp <;> omega
  · rw [body]
    apply Fits.weaken
    · apply Fits.bind (readAll_ok _ _ _ hb)
      apply Fits.bind (pass_ok (update a (tops v)) v _ _ hb (updateLen _ _))
      apply Fits.bind (emit_ok a.output _ _)
      exact Fits.ret _ _
    · unfold fuel
      omega

variable [Finite Q]
lemma loop_ok (t m : ℕ) (c : Cfg k Bool Q u) (v : Bank (sz k))
    (hr : Rep c v) (hb : ∀ i, (v i).length ≤ m)
    (ht : (tm.runFrom c t).Halted) :
    ∃ w, Fits (loop (body tm) c.state) (box (bank v) c.output.reverse []) ()
      (box w (tm.runFrom c t).output.reverse []) (t * fuel k (m+2*t) + 1) := by
  induction t generalizing m c v with
  | zero =>
    change c.state = none at ht
    rw [ht,zero_mul,zero_add]
    refine ⟨bank v,?_⟩
    exact Fits.exit (Fits.ret _ _)
  | succ t ih =>
    cases hq : c.state with
    | none =>
      have hh := tm.runFrom_eq_of_halt c (Nat.zero_le (t+1)) hq
      rw [hh]
      refine ⟨bank v, ?_⟩
      exact (Fits.exit (t := 1) (body := body tm) (x := none) (Fits.ret _ _)).weaken
        (by omega)
    | some q =>
      have hh : tm.runFrom c (t+1) = tm.runFrom (tm.step c) t :=
        Function.iterate_succ_apply _ _ _
      rw [hh] at ht ⊢
      obtain ⟨v',hv',hb',hstep⟩ := body_ok tm hr hq _ hb
      obtain ⟨w,hw⟩ := ih (m+2) _ v' hv' hb' ht
      rw [← hq]
      refine ⟨w,(Fits.again (body := body tm) (x := c.state) hstep hw).weaken ?_⟩
      rw [Nat.succ_mul t, show m+2+2*t = m+2*(t+1) by omega]
      have hf : fuel k m ≤ fuel k (m + 2*(t+1)) := by unfold fuel; gcongr; omega
      omega

def emulator : Code Unit :=
  (setup (k+k)).bind fun _ =>
    (loop (body tm) (some tm.q₀)).bind fun _ => rev 2 1

def limit (k n t : ℕ) : ℕ :=
  24*n+30*(k+k)+40 + ((t * fuel k (n+1+2*t)+1) + (5*t+2)) + 2

lemma emulator_ok (x : Bits) (t : ℕ) (ht : (tm.runFrom (tm.initCfg x) t).Halted) :
    ∃ j, firstHalt (compile (emulator tm)) x (fun _ => false) j ∧
      readOutput (run (compile (emulator tm)) x (fun _ => false) j) j =
        (tm.runFrom (tm.initCfg x) t).output ∧ j ≤ limit k x.length t := by
  have hb : ∀ i : Fin (sz k), (seed x i).length ≤ x.length+1 := by
    intro i
    unfold seed
    refine Fin.cases ?_ ?_ i
    · simp
    intro r
    rw [Fin.cons_succ]
    refine Fin.cases ?_ ?_ r <;> simp
  obtain ⟨w,hw⟩ := loop_ok tm t (x.length+1) _ _ (seedRep tm.q₀ x) hb ht
  let y := (tm.runFrom (tm.initCfg x) t).output
  have ho : y.length ≤ t := by
    have h := tm.length_output_runFrom_le (tm.initCfg x) t
    exact h.trans_eq (Nat.zero_add _)
  have hh : Fits (emulator tm) (init x) () (box w [] y)
      (24*x.length+30*(k+k)+40 +
        ((t * fuel k (x.length+1+2*t)+1) + (5*t+2))) := by
    apply Fits.bind (setup_ok (k+k) x)
    apply Fits.bind hw
    have h := rev12 w y.reverse []
    rw [List.reverse_reverse,List.append_nil,List.length_reverse] at h
    exact h.weaken (by omega)
  obtain ⟨i,hi,hle⟩ := hh
  have h := finish (emulator tm) (ys := y) hi rfl
  exact ⟨i+2,h.1,h.2,Nat.add_le_add_right hle 2⟩

lemma limit_le (k n t m : ℕ) (hn : n+1 ≤ m) (ht : t ≤ m) :
    limit k n t ≤ (1000*(k+1))*m^2 := by
  have hm : 1 ≤ m := by omega
  have hw : limit k n t ≤ limit k m m := by
    unfold limit fuel
    gcongr <;> omega
  apply hw.trans
  unfold limit fuel sz
  have hsq := Nat.mul_le_mul_right m hm
  have hk := Nat.mul_le_mul_left k hm
  have hk' := Nat.mul_le_mul_left k hsq
  nlinarith

open MultiTapeTM in
lemma transfer {f : Bits → Bits}
    (hf : ComputableInPolyTime f (Function.Embedding.refl Bits) (Function.Embedding.refl Bits)) :
    ∃ (A : Program) (C d : ℕ), Deterministic A ∧ 0 < C ∧
      ∀ x : Bits, ∃ j, firstHalt A x (fun _ => false) j ∧
        readOutput (run A x (fun _ => false) j) j = f x ∧ j ≤ C*(x.length+1)^d := by
  obtain ⟨t,s,ht,_,l,S,hS,M,hM⟩ := hf
  obtain ⟨C,d,hc⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  refine ⟨compile (emulator M), 1000*(l+1)*(C+1)^2, (d+1)*2, compiled_det _, by positivity,?_⟩
  intro x
  obtain ⟨⟨j,hj,he⟩,hb,_⟩ := hM x
  simp only [Function.Embedding.refl_apply] at hj he hb
  change (M.runFrom (M.initCfg x) j).Halted at hj
  change (M.runFrom (M.initCfg x) j).output = f x at he
  have hhalt := (runsInTime_iff_halted.mp hb)
  obtain ⟨i,hi,ho,hl⟩ := emulator_ok M x (t x.length) hhalt
  refine ⟨i,hi,?_,hl.trans ?_⟩
  · rw [ho]
    rcases le_total j (t x.length) with h|h
    · rw [M.runFrom_eq_of_halt _ h hj]; exact he
    · rw [M.runFrom_eq_of_halt _ h hhalt] at he
      exact he
  · rw [pow_mul,mul_assoc,← mul_pow]
    apply limit_le
    · exact (Nat.le_pow (Nat.succ_pos d)).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact (hc _).trans (by gcongr <;> omega)

end

end FuzzyAsm

theorem solution (f : Bits → Bits)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f (Function.Embedding.refl Bits)
      (Function.Embedding.refl Bits)) :
    ∃ (A : Program) (C d : ℕ), Deterministic A ∧ 0 < C ∧
      ∀ x : Bits, ∃ j, firstHalt A x (fun _ => false) j ∧
        readOutput (run A x (fun _ => false) j) j = f x ∧ j ≤ C*(x.length+1)^d := by
  exact FuzzyAsm.transfer hf
