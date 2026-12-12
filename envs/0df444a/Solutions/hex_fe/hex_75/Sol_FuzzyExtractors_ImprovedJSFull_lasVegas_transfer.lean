-- Prove2me | solution 1 for FuzzyExtractors.ImprovedJSFull.lasVegas_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T04:38:42.301306+00:00
-- url     : https://prove2.me/submissions/eb27c5d7-7608-4dbf-adc8-351e27b0705c

import Mathlib
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_20.hex_7e.Def_FuzzyExtractors_ImprovedJSFull_Refinement
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_50.hex_99.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Deterministic

open FuzzyExtractors.ImprovedJSFull
namespace FuzzyRand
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

lemma out_len (i : Fin 3) {q m r n t} (p : Path A q m r n t) :
    (n i).length ≤ (m i).length + t := by
  induction p with
  | refl => omega
  | step he =>
    generalize A.instr _ = a at he
    cases a <;> simp [Cmd.exec] at he <;> rcases he with ⟨rfl,rfl,rfl⟩ <;>
      simp [Function.update_apply] <;> split <;> simp_all; omega
  | trans _ _ ih jh => omega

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
    ∃ w, Fits (emulator tm) (init x) ()
      (box w [] (tm.runFrom (tm.initCfg x) t).output) (limit k x.length t) ∧
      w.length ≤ x.length + limit k x.length t := by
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
  have h := out_len (emulator tm) 0 hi
  change (w.map some).length ≤ (x.map some).length + i at h
  simp only [List.length_map] at h
  refine ⟨w,⟨i,hi,?_⟩,?_⟩ <;> unfold limit <;> omega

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


end

lemma rev10 (x z y : Bits) :
    Fits (rev 2 0) (box x z y) () (box (z.reverse ++ x) [] y) (5*z.length+2) := by
  induction z generalizing x with
  | nil =>
    apply Fits.exit
    apply Fits.bind (u := 1) (t := 1) (read1 _ _ _)
    exact Fits.ret _ _
  | cons a z ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    apply Fits.weaken
    · apply Fits.again (z := ())
      · apply Fits.bind (read1 _ _ _)
        apply Fits.bind (pop1 a x z y)
        apply Fits.bind (push0 a x z y)
        exact Fits.ret _ _
      · exact ih (a::x)
    · omega

def eraseBody (_ : Unit) : Code (Unit ⊕ Unit) :=
  (read 0).bind fun
    | none => Code.ret (.inr ())
    | some _ => (pop 0).bind fun _ => Code.ret (.inl ())

lemma erase_ok (x y : Bits) :
    Fits (loop eraseBody ()) (box x [] y) () (box [] [] y) (3*x.length+2) := by
  induction x with
  | nil =>
    apply Fits.exit
    apply Fits.bind (u := 1) (t := 1) (read0 _ _ _)
    exact Fits.ret _ _
  | cons a x ih =>
    apply Fits.weaken
    · apply Fits.again (z := ())
      · apply Fits.bind (read0 _ _ _)
        apply Fits.bind (pop0 _ _ _ _)
        exact Fits.ret _ _
      · exact ih
    · simp; omega

def clean : Code Unit :=
  (loop eraseBody ()).bind fun _ =>
    (read 1).bind fun tag =>
      if tag = some true then
        (pop 1).bind fun _ => (rev 1 2).bind fun _ => rev 2 0
      else Code.ret ()

def outcome (a : Bool × Bits) : Mem := if a.1 then init a.2 else box [] [] (false :: a.2)

lemma clean_ok (x : Bits) (a : Bool × Bits) :
    Fits clean (box x [] (a.1::a.2)) () (outcome a) (3*x.length+10*a.2.length+10) := by
  cases a with
  | mk b y =>
    cases b with
    | false =>
      apply Fits.weaken
      · apply Fits.bind (erase_ok _ _)
        apply Fits.bind (read2 _ _ _)
        exact Fits.ret _ _
      · dsimp; omega
    | true =>
      apply Fits.weaken
      · apply Fits.bind (erase_ok _ _)
        apply Fits.bind (read2 _ _ _)
        apply Fits.bind (pop2 _ _ _ _)
        apply Fits.bind (rev21 _ _ _)
        apply Fits.weaken (t := 5*y.length+2)
        · have hh := rev10 [] y.reverse []
          simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at hh ⊢
          have he : outcome (true,y) = box y [] [] := by funext i; fin_cases i <;> rfl
          rw [he]
          exact hh
        · exact le_rfl
      · dsimp; omega

open MultiTapeTM hiding step
lemma total_code (f : Bits → Bool × Bits)
    (hf : ComputableInPolyTime (fun x => (f x).1 :: (f x).2) encBits encBits) :
    ∃ (A : Code Unit) (C d : ℕ), ∀ x, Fits A (init x) () (outcome (f x)) (C*(x.length+1)^d) := by
  obtain ⟨t,s,ht,_,l,S,hS,M,hM⟩ := hf
  obtain ⟨C,d,hc⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  refine ⟨(emulator M).bind fun _ => clean, (14*(1000*(l+1))+13)*(C+1)^2, (d+1)*2, ?_⟩
  intro x
  obtain ⟨⟨j,hj,he⟩,hb,_⟩ := hM x
  change (M.runFrom (M.initCfg x) j).Halted at hj
  change (M.runFrom (M.initCfg x) j).output = (f x).1 :: (f x).2 at he
  change M.RunsInTime x (t x.length) at hb
  have hhalt := (runsInTime_iff_halted.mp hb)
  obtain ⟨w,hw,hb'⟩ := emulator_ok M x (t x.length) hhalt
  have ho : (M.runFrom (M.initCfg x) (t x.length)).output = (f x).1 :: (f x).2 := by
    rcases le_total j (t x.length) with h|h
    · rw [M.runFrom_eq_of_halt _ h hj]; exact he
    · rw [M.runFrom_eq_of_halt _ h hhalt] at he; exact he
  rw [ho] at hw
  apply (Fits.bind (K := fun _ => clean) hw (clean_ok w (f x))).weaken
  have hy : (f x).2.length+1 ≤ t x.length := by
    have hh := M.length_output_runFrom_le (M.initCfg x) (t x.length)
    rw [ho,List.length_cons] at hh
    exact hh.trans_eq (Nat.zero_add _)
  let m := (C+1)*(x.length+1)^(d+1)
  have hm : x.length+1 ≤ m :=
    (Nat.le_pow (Nat.succ_pos d)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have ht' : t x.length ≤ m := (hc _).trans (by unfold m; gcongr <;> omega)
  have hl := limit_le l x.length (t x.length) m hm ht'
  have hs : t x.length ≤ limit l x.length (t x.length) := by unfold limit; omega
  rw [pow_mul,mul_assoc,← mul_pow]
  change _ ≤ _ * m^2
  have hh : m ≤ m^2 := Nat.le_pow (by decide)
  rw [add_mul,mul_assoc]
  omega

def state (x p : Bits) := if p.isEmpty then false :: x else true :: (frame x ++ p)
def payload (y : Bits) := if y.headD false then unframe y.tail else y.tail
def prior (y : Bits) := if y.headD false then dropFrame y.tail else []
def protocol (N : Bits → ℕ) (trial : Bits × Bits → Option Bits) (y : Bits) : Bool × Bits :=
  let x := payload y.tail
  let s := prior y.tail ++ [y.headD false]
  if s.length < N x then (true,state x s)
  else if (trial (x,s)).isSome then (false, (trial (x,s)).getD [])
  else (true,state x [])

lemma protocol_eq (N : Bits → ℕ) (trial : Bits × Bits → Option Bits) (x p : Bits) (b : Bool) :
    protocol N trial (b :: state x p) =
      let s := p ++ [b]
      if s.length < N x then (true,state x s)
      else if (trial (x,s)).isSome then (false, (trial (x,s)).getD [])
      else (true,state x []) := by
  have hh : payload (state x p) = x ∧ prior (state x p) = p := by
    cases p <;> simp [payload,prior,state]
  simp only [protocol,List.tail_cons,List.headD_cons,hh.1,hh.2]

open ComputableTidilyInPolyTime

@[fun_prop] lemma state_pt {x p : Bits → Bits}
    (hx : ComputableTidilyInPolyTime x encBits encBits)
    (hp : ComputableTidilyInPolyTime p encBits encBits) :
    ComputableTidilyInPolyTime (fun a => state (x a) (p a)) encBits encBits := by
  have hf : ComputableTidilyInPolyTime (fun a => frame (x a)) encBits encBits :=
    (bitsFrame encBits).comp hx
  unfold state
  fun_prop

lemma protocol_pt {N : Bits → ℕ} {trial : Bits × Bits → Option Bits}
    (hN : ComputableInPolyTime N encBits encUnary)
    (ht : ComputableInPolyTime trial (encPair encBits encBits) (encOption encBits)) :
    ComputableInPolyTime (fun a => (protocol N trial a).1 :: (protocol N trial a).2)
      encBits encBits := by
  have hh : ComputableTidilyInPolyTime (fun x : Bits => x.headD false) encBits encBool :=
    headD (encL := encBits) _
  have hx : ComputableTidilyInPolyTime payload encBits encBits := by
    unfold payload; fun_prop
  have hp : ComputableTidilyInPolyTime prior encBits encBits := by
    unfold prior; fun_prop
  have hX := hx.comp bitsTail
  have hs := bitsAppend (hp.comp bitsTail) (bitsCons hh (const []))
  have hn := hN.tidy.comp hX
  have tr := ht.tidy.comp (hX.prod hs)
  have hl := length_bits.comp hs
  apply ComputableInPolyTime.of_tidy
  have hAll : ComputableTidilyInPolyTime (protocol N trial) encBits (encPair encBool encBits) := by
    exact ite_decide (condition := fun a => ((prior a.tail) ++ [a.headD false]).length <
        N (payload a.tail)) (unary_lt.comp (hl.prod hn))
      ((const true).prod (state_pt hX hs))
      ((optionIsSome tr).ite' ((const false).prod (optionGetDWithInput tr (const [])))
        ((const true).prod (state_pt hX (const []))))
  exact bitsCons hAll.fst' hAll.snd'

inductive Walk (P : Program) : Configuration → Configuration → ℕ → Prop where
  | refl {c} : Walk P c c 0
  | step {c d} (hp : c.pc ≠ none) (hs : ∀ b, step P b c = d) : Walk P c d 1
  | trans {c d e n m} (h : Walk P c d n) (g : Walk P d e m) : Walk P c e (n+m)

noncomputable section
variable (A : Code Unit)
def off := (compile A).length

def adapt (i : ℕ) : Instruction → Instruction
  | ins => if i = 0 then .move 0 .left (off A)
    else match ins with
      | .halt => .read 1 (off A+1) (off A+5) (off A+5)
      | x => x

def extra : Program :=
  [.write 0 (some false) (off A+1), .move 0 .left (off A+2), .coin (off A+3) (off A+4),
   .write 0 (some false) (addr A (.inl A.start)),.write 0 (some true) (addr A (.inl A.start)),
   .move 1 .right (off A+6), .halt]

def machine : Program :=
  (List.ofFn fun i : Fin (off A) => adapt A i.val (atPc A i.val)) ++ extra A

lemma atmain (q : A.Q ⊕ Unit) :
    (machine A)[addr A q]? = some (adapt A (addr A q) (main A q)) := by
  have hi := lookup_main A q
  have h : addr A q < off A := List.getElem?_eq_some_iff.mp hi |>.choose
  rw [machine,List.getElem?_append_left (by simpa),List.getElem?_eq_getElem (by simpa),
    List.getElem_ofFn]
  have he := lookup A (addr A q) (by simpa only [off,compile,List.length_ofFn] using h)
  rw [hi] at he
  rw [Option.some.inj he]

lemma ataux (q : A.Q ⊕ Unit) :
    (machine A)[addr A q + 1]? = some (adapt A (addr A q + 1) (aux A q)) := by
  have hi := lookup_aux A q
  have h : addr A q + 1 < off A := List.getElem?_eq_some_iff.mp hi |>.choose
  rw [machine,List.getElem?_append_left (by simpa),List.getElem?_eq_getElem (by simpa),
    List.getElem_ofFn]
  have he := lookup A (addr A q + 1) (by simpa only [off,compile,List.length_ofFn] using h)
  rw [hi] at he
  rw [Option.some.inj he]

lemma atextra (i : ℕ) : (machine A)[off A+i]? = (extra A)[i]? := by
  rw [machine,List.getElem?_append_right (by simp)]
  simp

lemma single {q : A.Q} {m n : Mem} {r t} {c : Configuration}
    (h : Sim A c (.inl q) m) (he : (A.instr q).exec m = (r,n,t)) :
    Walk (machine A) c ((step (compile A) false)^[t] c) t := by
  have hn : c.pc ≠ none := by rw [h.1];simp
  have haddr : addr A (.inl q) ≠ 0 := by simp [addr]
  have hstep (b : Bool) : step (machine A) b c = step (compile A) false c := by
    simp only [step,h.1,atmain,lookup_main,adapt,if_neg haddr,main]
    cases A.instr q <;> rfl
  cases hh : A.instr q with
  | push i s x =>
    simp [hh,Cmd.exec] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    have hpc : (step (compile A) false c).pc = some (addr A (.inl q)+1) := by
      simp [step,h.1,lookup_main,main,hh]
    refine (Walk.step hn hstep).trans (Walk.step (by rw [hpc];simp) ?_)
    intro b
    change step (machine A) b _ = step (compile A) false (step (compile A) false c)
    simp only [step,h.1,lookup_main,main,hh,ataux,lookup_aux,aux,adapt,Nat.add_eq_zero_iff,
      one_ne_zero,and_false,if_false]
  | _ =>
    simp [hh,Cmd.exec] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    exact Walk.step hn hstep

lemma path_walk {q m r n t} (p : Path A q m r n t) {c} (h : Sim A c q m) :
    Walk (machine A) c ((step (compile A) false)^[t] c) t := by
  induction p generalizing c with
  | refl => exact .refl
  | step he => exact single A h he
  | trans h₁ _ ih jh =>
    have hw := (ih h).trans (jh (simulate_path A h₁ h))
    rw [← Function.iterate_add_apply,Nat.add_comm] at hw
    exact hw

def Pending (c : Configuration) (s : Bits) : Prop :=
  c.pc = some (off A+1) ∧ ∀ i, (c.tapes i).right₀ = ListBlank.mk (init s i)

def Done (c : Configuration) (out : Bits) : Prop :=
  c.pc = none ∧ (c.tapes 1).right₀ = ListBlank.mk (out.map some)

lemma prep (x : Bits) : ∃ c, Walk (machine A) (initial x) c 2 ∧ Pending A c (state x []) := by
  have h0 : (machine A)[0]? = some (.move 0 .left (off A)) := by
    have ho : 0 < off A := by simp [off,compile]
    rw [machine,List.getElem?_append_left (by simpa),List.getElem?_eq_getElem (by simpa),
      List.getElem_ofFn]
    simp [adapt]
  let c1 : Configuration :=
    ⟨some (off A),Function.update (initial x).tapes 0 (((initial x).tapes 0).move .left)⟩
  let c2 : Configuration :=
    ⟨some (off A+1),Function.update c1.tapes 0 ((c1.tapes 0).write (some false))⟩
  have h1 : Walk (machine A) (initial x) c1 1 := by
    apply Walk.step (by simp [initial])
    intro b; simp [step,h0,initial,c1]
  have h2 : Walk (machine A) c1 c2 1 := by
    apply Walk.step (by simp [c1])
    have he := atextra A 0
    rw [Nat.add_zero] at he; intro b; simp [step,c1,he,c2,extra]
  refine ⟨c2,h1.trans h2,rfl,?_⟩
  intro i
  by_cases hi : i = 0
  · subst i
    simp [c2,c1,state,initial,Tape.mk₁,Tape.mk₂,init]
  · simp [c2,c1,initial,Tape.mk₁,Tape.mk₂,init,hi]

def moved (c : Configuration) : Configuration :=
  ⟨some (off A+2), Function.update c.tapes 0 ((c.tapes 0).move .left)⟩

lemma move_start {s c} (h : Pending A c s) : Walk (machine A) c (moved A c) 1 := by
  apply Walk.step (by simp [h.1])
  intro b; simp only [step,h.1,atextra]; rfl

lemma branch_start {s c} (h : Pending A c s) (b : Bool) :
    ∃ c', Walk (machine A) (step (machine A) b (moved A c)) c' 1 ∧
      Sim A c' (.inl A.start) (init (b::s)) := by
  let e := moved A c
  let d : Configuration :=
    ⟨some (addr A (.inl A.start)),Function.update e.tapes 0 ((e.tapes 0).write (some b))⟩
  refine ⟨d,?_,rfl,?_⟩
  · cases b <;> simp [step,moved,atextra,extra]
    all_goals
      apply Walk.step (by simp)
      intro b'
      simp [step,atextra,extra,d,e,moved]
  · intro i
    by_cases hi : i = 0
    · subst i
      simp only [d,e,moved,Function.update_self]
      rw [← Tape.mk'_left_right₀ (c.tapes 0), Tape.move_left_mk',Tape.write_mk',
        Tape.mk'_right₀,ListBlank.tail_cons,h.2,ListBlank.cons_mk]
      rfl
    · simp [d,e,moved,hi,h.2,init]

lemma mainEnd :
    (machine A)[addr A (.inr ())]? = some (.read 1 (off A+1) (off A+5) (off A+5)) := by
  rw [atmain]; simp [adapt,addr,main]

lemma branch {s c m} (h : Pending A c s) {b : Bool} {a : Bool × Bits}
    (hf : Fits A (init (b :: s)) () (outcome a) m) :
    ∃ d t, t ≤ m+4 ∧ Walk (machine A) (step (machine A) b (moved A c)) d t ∧
      if a.1 then Pending A d a.2 else Done d a.2 ∧ a.2.length ≤ t := by
  obtain ⟨d,w,hd⟩ := branch_start A h b
  obtain ⟨u,p,hu⟩ := hf
  have ws := w.trans (path_walk A p hd)
  let e := (step (compile A) false)^[u] d
  have he : Sim A e (.inr ()) (outcome a) := simulate_path A p hd
  have hi := mainEnd A
  rcases a with ⟨_|_,y⟩
  · let e1 : Configuration := ⟨some (off A + 5),e.tapes⟩
    let e2 : Configuration :=
      ⟨some (off A+6),Function.update e.tapes 1 ((e.tapes 1).move .right)⟩
    let e3 : Configuration := ⟨none,e2.tapes⟩
    have w1 : Walk (machine A) e e1 1 := by
      apply Walk.step (by simp [he.1])
      intro b'
      simp only [step,he.1,hi,he.head]
      rfl
    have w2 : Walk (machine A) e1 e2 1 := by
      apply Walk.step (by simp [e1])
      intro b'
      simp [step,e1,e2,atextra,extra]
    have w3 : Walk (machine A) e2 e3 1 := by
      apply Walk.step (by simp [e2])
      intro b'
      simp [step,e2,e3,atextra,extra]
    refine ⟨e3,1+u+1+1+1,by omega,((ws.trans w1).trans w2).trans w3,?_⟩
    change Done e3 y ∧ y.length ≤ _
    refine ⟨⟨rfl,?_⟩,?_⟩
    · simp only [e3,e2,Function.update_self]
      rw [← Tape.mk'_left_right₀ (e.tapes 1),Tape.move_right_mk',Tape.mk'_right₀,he.2,
        ListBlank.tail_mk]
      rfl
    · have hl := out_len A 1 p
      change ((false::y).map some).length ≤ [].length + u at hl
      simp at hl; omega
  · let e1 : Configuration := ⟨some (off A + 1),e.tapes⟩
    have w1 : Walk (machine A) e e1 1 := by
      apply Walk.step (by simp [he.1])
      intro b'
      simp only [step,he.1,hi,he.head]
      rfl
    refine ⟨e1,1+u+1,by omega,ws.trans w1,?_⟩
    exact ⟨rfl,he.2⟩

def avg (k : ℕ) (f : (Fin k → Bool) → ℝ) : ℝ := (∑ v, f v) / 2^k

lemma avg_succ (k : ℕ) (f : (Fin (k+1) → Bool) → ℝ) :
    avg (k+1) f = (avg k (fun v => f (Fin.cons false v)) +
                      avg k (fun v => f (Fin.cons true v)))/2 := by
  unfold avg
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool,pow_succ]
  simp only [Fin.consEquiv,Equiv.coe_fn_mk]
  ring

def ev (P : Program) (c : Configuration) (v : ℕ → Bool) : ℕ → Configuration
  | 0 => c
  | t+1 => step P (v t) (ev P c v t)

lemma ev_run (P : Program) (x : Bits) (v : ℕ → Bool) (n : ℕ) :
    ev P (initial x) v n = run P x v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ev,ih,run]

lemma ev_succ (P : Program) (c : Configuration) (v : ℕ → Bool) (n : ℕ) :
    ev P c v (n+1) = ev P (step P (v 0) c) (fun i => v (i+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ev,ih]; conv => rhs; rw [ev]

lemma ev_halt (P : Program) {c : Configuration} (hc : c.pc = none) (v : ℕ → Bool) (n : ℕ) :
    ev P c v n = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ev,ih]; simp [step,hc]

def live (P : Program) (c : Configuration) (n : ℕ) : ℝ :=
  avg n fun v => if (ev P c (extendCoins v) n).pc ≠ none then 1 else 0

lemma live_nn (P : Program) (c : Configuration) (n : ℕ) : 0 ≤ live P c n := by
  unfold live avg
  positivity

lemma live_eq (P : Program) (x : Bits) (n : ℕ) :
    survivalMass P x n = ENNReal.ofReal (live P (initial x) n) := by
  unfold survivalMass live avg
  simp only [PMF.map_apply, eq_comm (a := true), decide_eq_true_eq,ev_run]
  rw [tsum_fintype,Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  refine Finset.sum_congr rfl fun v _ => ?_
  split <;> simp [PMF.uniformOfFintype_apply, Fintype.card_bool,
    ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2^n),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]

lemma live_succ (P : Program) (c : Configuration) (n : ℕ) :
    live P c (n+1) = (live P (step P false c) n + live P (step P true c) n)/2 := by
  have hs (v : Fin n → Bool) (b : Bool) :
      ev P c (extendCoins (Fin.cons b v)) (n+1) =
        ev P (step P b c) (extendCoins v) n := by
    rw [ev_succ]
    have h0 : extendCoins (Fin.cons b v : Fin (n+1) → Bool) 0 = b := by simp [extendCoins]
    rw [h0]
    congr 1
    funext i
    by_cases hi : i < n
    · rw [extendCoins,extendCoins,dif_pos (by omega : i+1<n+1),dif_pos hi]
      exact Fin.cons_succ (α := fun _ : Fin (n+1) => Bool) b v ⟨i,hi⟩
    · simp [extendCoins,hi]
  simp only [live,avg_succ,hs]

def V (P : Program) (c : Configuration) (n : ℕ) :=
  ∑ i ∈ Finset.range n, live P c i

lemma V_mono (P : Program) (c : Configuration) (n : ℕ) : V P c n ≤ V P c (n+1) := by
  rw [V,V,Finset.sum_range_succ]
  exact le_add_of_nonneg_right (live_nn P c n)

lemma V_halt (P : Program) {c : Configuration} (hc : c.pc = none) (n : ℕ) : V P c n = 0 := by
  simp [V,live,avg,ev_halt P hc,hc]

lemma V_succ (P : Program) {c : Configuration} (hc : c.pc ≠ none) (n : ℕ) :
    V P c (n+1) = 1 + (V P (step P false c) n + V P (step P true c) n)/2 := by
  have h0 : live P c 0 = 1 := by simp [live,avg,ev,hc]
  unfold V
  rw [Finset.sum_range_succ',h0,add_comm]
  simp_rw [live_succ]
  rw [← Finset.sum_div,Finset.sum_add_distrib]

lemma Walk.bound {P : Program} {c d t} (w : Walk P c d t) (n : ℕ) :
    V P c n ≤ t + V P d n := by
  induction w with
  | refl => simp
  | @step c d hp hs =>
    apply (V_mono P c n).trans
    rw [V_succ P hp,hs,hs]; norm_num
  | trans _ _ ih jh => push_cast; linarith

lemma Walk.stop {P : Program} {c d t} (w : Walk P c d t)
    {v : ℕ → Bool} {n : ℕ} (h : (ev P c v n).pc = none) :
    ∃ u j, (ev P d u j = ev P c v n) ∧ j + t = n := by
  induction w generalizing v n with
  | refl => exact ⟨v,n,rfl,rfl⟩
  | step hp hs =>
    cases n with
    | zero => exact (hp h).elim
    | succ n =>
      rw [ev_succ,hs]
      exact ⟨_,n,rfl,rfl⟩
  | trans _ _ ih jh =>
    obtain ⟨u,j,hu,hj⟩ := ih h
    obtain ⟨u',j',hu',hj'⟩ := jh (hu ▸ h : (ev _ _ u j).pc = none)
    exact ⟨u',j',hu'.trans hu,by omega⟩

variable (N : Bits → ℕ) (trial : Bits × Bits → Option Bits) (x : Bits)

def failure (p : Bits) (k : ℕ) :=
  avg k fun v => if trial (x,p ++ List.ofFn v) = none then 1 else 0

lemma failure_step (p : Bits) (k : ℕ) :
    failure trial x p (k+1) =
    (failure trial x (p ++ [false]) k + failure trial x (p ++ [true]) k)/2 := by
  rw [failure,avg_succ]
  simp [failure,List.ofFn_succ]

def Good (P : Program) (c : Configuration) (n : ℕ) : Prop :=
  ∀ (v : ℕ → Bool) (j : ℕ), j ≤ n → (ev P c v j).pc = none →
  ∃ s y : Bits, s.length = N x ∧ trial (x,s) = some y ∧ Done (ev P c v j) y ∧ y.length ≤ j

lemma Walk.good {P : Program} {c d t n} (w : Walk P c d t)
    (g : Good N trial x P d n) : Good N trial x P c n := by
  intro v j hj hv
  obtain ⟨u,i,hu,hi⟩ := w.stop hv
  obtain ⟨s,y,hs,ht,hd,hl⟩ := g u i (by omega) (by rw [hu];exact hv)
  rw [hu] at hd
  exact ⟨s,y,hs,ht,hd,by omega⟩

lemma Walk.accept {P : Program} {c d t n} (w : Walk P c d t)
    {s y : Bits} (hs : s.length = N x) (ht : trial (x,s) = some y)
    (hd : Done d y) (hl : y.length ≤ t) : Good N trial x P c n := by
  intro v j hj hv
  obtain ⟨u,i,hu,hi⟩ := w.stop hv
  rw [ev_halt P hd.1] at hu
  exact ⟨s,y,hs,ht,hu ▸ hd,by omega⟩

def cost (m : ℕ) : ℝ := m+6

def credit (m : ℕ) (p : Bits) (k : ℕ) : ℝ :=
  k * cost m + failure trial x p k * (2 * N x * cost m)

lemma rebase {m : ℕ} (h : failure trial x [] (N x) ≤ 1/2) :
    credit N trial x m [] (N x) ≤ 2 * N x * cost m := by
  have h0 : 0 ≤ cost m := by unfold cost; positivity
  unfold credit
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * (N x : ℝ) * cost m by positivity)]

def Valid (m : ℕ) (n : ℕ) : Prop :=
  ∀ (p : Bits) (k : ℕ) (c : Configuration), p.length + k = N x → 0 < k →
    Pending A c (state x p) →
    V (machine A) c n ≤ credit N trial x m p k ∧ Good N trial x (machine A) c n

lemma valid_all {m : ℕ} (hpos : 0 < N x) (hf : failure trial x [] (N x) ≤ 1/2)
    (hm : ∀ p : Bits, p.length < N x → ∀ b,
      Fits A (init (b :: state x p)) () (outcome (protocol N trial (b :: state x p))) m)
    (n : ℕ) : Valid A N trial x m n := by
  induction n with
  | zero =>
    intro p k c _ _ hc
    refine ⟨?_,?_⟩
    · simp only [V,Finset.range_zero,Finset.sum_empty]
      unfold credit cost failure avg
      positivity
    · intro v j hj hv
      obtain rfl : j = 0 := by omega
      simp [ev,hc.1] at hv
  | succ n ih =>
    intro p k c hp hk hc
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    have hbit (b : Bool) : V (machine A) (step (machine A) b (moved A c)) n ≤
          (m:ℝ)+4 + credit N trial x m (p++[b]) i ∧
          Good N trial x (machine A) (step (machine A) b (moved A c)) n := by
      have hlen : (p++[b]).length + i = N x := by simp;omega
      obtain ⟨d,t,ht,w,hd⟩ := branch A hc (hm p (by omega) b)
      have hle : (t:ℝ) ≤ m+4 := by exact_mod_cast ht
      have hw := w.bound n
      rw [protocol_eq] at hd
      dsimp only at hd
      by_cases hi : 0 < i
      · rw [if_pos (by omega : (p++[b]).length < N x)] at hd
        have res := ih (p++[b]) i d hlen hi hd
        exact ⟨hw.trans (add_le_add hle res.1),w.good N trial x res.2⟩
      obtain rfl : i = 0 := by omega
      rw [if_neg (by omega : ¬(p++[b]).length < N x)] at hd
      cases he : trial (x,p++[b]) with
      | none =>
        rw [he] at hd
        have res := ih [] (N x) d (by simp) hpos hd
        refine ⟨hw.trans (add_le_add hle ?_),w.good N trial x res.2⟩
        simpa [credit,failure,avg,he] using res.1.trans (rebase N trial x hf)
      | some y =>
        rw [he] at hd
        change Done d y ∧ y.length ≤ t at hd
        refine ⟨hw.trans (add_le_add hle ?_),w.accept N trial x (by simpa using hlen) he hd.1 hd.2⟩
        simp [V_halt _ hd.1.1,credit,failure,avg,he]
    have hl : (moved A c).pc ≠ none := by simp [moved]
    have hw := move_start A hc
    refine ⟨(hw.bound (n+1)).trans ?_,hw.good N trial x ?_⟩
    · rw [V_succ _ hl]
      have hb := (hbit false).1
      have ht := (hbit true).1
      unfold credit cost at hb ht ⊢
      rw [failure_step]
      push_cast
      linarith
    · intro v j hj hv
      cases j with
      | zero => exact (hl hv).elim
      | succ j =>
        rw [ev_succ] at hv ⊢
        obtain ⟨s,y,hs,ht,hd,hy⟩ := (hbit (v 0)).2 _ j (by omega) hv
        exact ⟨s,y,hs,ht,hd,by omega⟩
end

end FuzzyRand

open FuzzyRand Turing Turing.MultiTapeTM

theorem solution (N : Bits → ℕ) (trial : Bits × Bits → Option Bits)
    (hN : ComputableInPolyTime N encBits encUnary)
    (ht : ComputableInPolyTime trial (encPair encBits encBits) (encOption encBits)) :
    ∃ (A : Program) (C d : ℕ), 0 < C ∧ ∀ x : Bits, 0 < N x →
      (∑ v : Fin (N x) → Bool, if trial (x,List.ofFn v) = none then (1:ℝ) else 0) /
        (2:ℝ)^(N x) ≤ 1/2 →
      expectedSteps A x ≤ (↑(C*(x.length+1)^d) : ENNReal) ∧
      ∀ c j, firstHalt A x c j → ∃ seed : Bits, seed.length = N x ∧
        trial (x,seed) = some (readOutput (run A x c j) j) := by
  obtain ⟨A,C,d,hA⟩ := total_code (protocol N trial) (protocol_pt hN ht)
  let M (x : Bits) := C*(2*x.length + N x + 5)^d
  have hn : PolyBounded List.length N := hN.tidy.polyBounded
  have hM : PolyBounded List.length M :=
    (PolyBounded.const C).mul ((((PolyBounded.const 2).mul .self).add hn).add (.const 5) |>.pow d)
  have hT := (PolyBounded.const 2).add (((PolyBounded.const 2).mul hn).mul (hM.add (.const 6)))
  obtain ⟨c,e,hle⟩ := hT.exists_le
  refine ⟨machine A,c+1,e,by omega,?_⟩
  intro x hpos hf
  have hf' : failure trial x [] (N x) ≤ 1/2 := by simpa [FuzzyRand.failure,avg] using hf
  obtain ⟨q,hw,hq⟩ := prep A x
  have hm (p : Bits) (hp : p.length < N x) (b : Bool) :
      Fits A (init (b :: state x p)) () (outcome (protocol N trial (b :: state x p))) (M x) := by
    refine (hA _).weaken ?_
    unfold M
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    unfold state
    split <;> simp [length_frame] <;> omega
  have hv (n : ℕ) := valid_all A N trial x hpos hf' hm n [] (N x) q (by simp) hpos hq
  constructor
  · rw [expectedSteps,ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro n
    simp_rw [live_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => live_nn _ _ _)]
    have hh := (hw.bound n).trans (add_le_add_right ((hv n).1.trans (rebase N trial x hf')) _)
    have hx : 2 + 2 * N x * (M x + 6) ≤ (c+1)*(x.length+1)^e :=
      (hle x).trans (Nat.mul_le_mul_right _ (Nat.le_succ c))
    have h' : V (machine A) (initial x) n ≤ (↑((c+1)*(x.length+1)^e) : ℝ) := by
      unfold cost at hh
      refine hh.trans ?_
      exact_mod_cast hx
    have he := ENNReal.ofReal_le_ofReal h'
    rw [ENNReal.ofReal_natCast] at he
    exact he
  · intro v j hj
    have g := hw.good N trial x (hv j).2
    obtain ⟨s,y,hs,ht,hd,hl⟩ := g v j le_rfl (by rw [ev_run]; exact hj.1)
    rw [ev_run] at hd
    refine ⟨s,hs,?_⟩
    simp only [readOutput,hd.2,ListBlank.nth_mk]
    rw [out_eq _ _ (by omega)]
    exact ht
