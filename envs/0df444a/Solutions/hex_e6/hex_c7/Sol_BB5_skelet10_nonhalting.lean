-- Prove2me | solution 1 for BB5.skelet10_nonhalting
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-09T16:30:39.467399+00:00
-- url     : https://prove2.me/submissions/97e15b1f-f065-4e80-8739-38920c20d2e9

import Mathlib
import Definitions.hex_06.hex_a4.Def_FCP_BusyBeaver
import Definitions.hex_db.hex_58.Def_BB5_Skelet10

/-!
# Skelet #10 never halts

Lean port of busycoq `verify/Skelet10.v` (following S. Ligocki, "Skelet #10"): the machine
runs a Fibonacci-base (Zeckendorf) counter, and each counter increment is a finite
sequence of steps; the proof proceeds by induction on the digit string.
The half-tape model, its bridge to `FCP.BusyBeaver.run`, and the reachability toolkit
follow the accepted Skelet #15 proof.
-/


namespace Sk10Proof
open FCP.BusyBeaver

/-! ## Layer 1: half-tape configurations -/

/-- One half of the tape, read outward from the head (index `0` is the adjacent cell). -/
def Side := ℕ → Bool

def cons (b : Bool) (s : Side) : Side := fun n => match n with
  | 0 => b
  | n + 1 => s n

def tl (s : Side) : Side := fun n => s (n + 1)

def zeros : Side := fun _ => false

theorem cons_tl (s : Side) : cons (s 0) (tl s) = s := by
  funext n; cases n <;> rfl

theorem cons_zeros : cons false zeros = zeros := by
  funext n; cases n <;> rfl

/-- A configuration: state, left side, scanned symbol, right side. -/
structure SC where
  q : Fin 5
  l : Side
  h : Bool
  r : Side

def stepS (M : TM 5) (c : SC) : Option SC :=
  match M.trans c.q c.h with
  | (_, _, none) => none
  | (w, true, some q') => some ⟨q', cons w c.l, c.r 0, tl c.r⟩
  | (w, false, some q') => some ⟨q', tl c.l, c.l 0, cons w c.r⟩

def runS (M : TM 5) (c : SC) : ℕ → Option SC
  | 0 => some c
  | t + 1 => (runS M c t).bind (stepS M)

/-- `c` is the configuration `s` seen from the head. -/
def Rep (c : Config 5) (s : SC) : Prop :=
  c.state = s.q ∧ c.tape c.head = s.h ∧ (∀ n : ℕ, c.tape (c.head - 1 - n) = s.l n) ∧
    (∀ n : ℕ, c.tape (c.head + 1 + n) = s.r n)

theorem rep_step (M : TM 5) (c : Config 5) (s : SC) (hr : Rep c s) :
    (step M c = none ∧ stepS M s = none) ∨
      ∃ c' s', step M c = some c' ∧ stepS M s = some s' ∧ Rep c' s' := by
  obtain ⟨hq, hh, hl, hrr⟩ := hr
  have hb : c.tape c.head = s.h := hh
  unfold step stepS
  rw [hq, hb]
  generalize M.trans s.q s.h = x
  obtain ⟨w, d, o⟩ := x
  cases o with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some q' =>
    right
    cases d
    · refine ⟨_, _, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · show Function.update c.tape c.head w (c.head - 1) = s.l 0
        rw [Function.update_apply, if_neg (by omega)]
        have := hl 0; simpa using this
      · intro n
        show Function.update c.tape c.head w (c.head - 1 - 1 - n) = s.l (n + 1)
        rw [Function.update_apply, if_neg (by omega)]
        have := hl (n + 1)
        rw [show c.head - 1 - ((n + 1 : ℕ) : ℤ) = c.head - 1 - 1 - n by omega] at this
        exact this
      · intro n
        show Function.update c.tape c.head w (c.head - 1 + 1 + n) = cons w s.r n
        rw [Function.update_apply]
        cases n with
        | zero => rw [if_pos (by omega)]; rfl
        | succ n =>
          rw [if_neg (by omega)]
          have := hrr n
          rw [show c.head - 1 + 1 + ((n + 1 : ℕ) : ℤ) = c.head + 1 + n by omega]
          exact this
    · refine ⟨_, _, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · show Function.update c.tape c.head w (c.head + 1) = s.r 0
        rw [Function.update_apply, if_neg (by omega)]
        have := hrr 0; simpa using this
      · intro n
        show Function.update c.tape c.head w (c.head + 1 - 1 - n) = cons w s.l n
        rw [Function.update_apply]
        cases n with
        | zero => rw [if_pos (by omega)]; rfl
        | succ n =>
          rw [if_neg (by omega)]
          have := hl n
          rw [show c.head + 1 - 1 - ((n + 1 : ℕ) : ℤ) = c.head - 1 - n by omega]
          exact this
      · intro n
        show Function.update c.tape c.head w (c.head + 1 + 1 + n) = s.r (n + 1)
        rw [Function.update_apply, if_neg (by omega)]
        have := hrr (n + 1)
        rw [show c.head + 1 + ((n + 1 : ℕ) : ℤ) = c.head + 1 + 1 + n by omega] at this
        exact this

theorem rep_run (M : TM 5) (c : Config 5) (s : SC) (hr : Rep c s) : ∀ t : ℕ,
    (run M c t = none ∧ runS M s t = none) ∨
      ∃ c' s', run M c t = some c' ∧ runS M s t = some s' ∧ Rep c' s' := by
  intro t
  induction t with
  | zero => exact Or.inr ⟨c, s, rfl, rfl, hr⟩
  | succ t ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨c', s', h1, h2, h3⟩
    · left; constructor
      · show (run M c t).bind (step M) = none; rw [h1]; rfl
      · show (runS M s t).bind (stepS M) = none; rw [h2]; rfl
    · rcases rep_step M c' s' h3 with ⟨g1, g2⟩ | ⟨c'', s'', g1, g2, g3⟩
      · left; constructor
        · show (run M c t).bind (step M) = none; rw [h1]; exact g1
        · show (runS M s t).bind (stepS M) = none; rw [h2]; exact g2
      · right; refine ⟨c'', s'', ?_, ?_, g3⟩
        · show (run M c t).bind (step M) = _; rw [h1]; exact g1
        · show (runS M s t).bind (stepS M) = _; rw [h2]; exact g2

/-- Non-halting transfers from the half-tape model. -/
theorem nonhalt_of_S (M : TM 5) (c : Config 5) (s : SC) (hr : Rep c s)
    (h : ∀ t, runS M s t ≠ none) : ∀ t, run M c t ≠ none := by
  intro t ht
  rcases rep_run M c s hr t with ⟨_, h2⟩ | ⟨c', s', h1, _, _⟩
  · exact h t h2
  · rw [h1] at ht; exact Option.some_ne_none _ ht

theorem rep_init : Rep (init (n := 5) (by omega)) ⟨0, zeros, false, zeros⟩ :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-! ### Reachability -/

/-- `Reach M s s'`: `s'` is reached from `s` in some number of steps. -/
def Reach (M : TM 5) (s s' : SC) : Prop := ∃ n, runS M s n = some s'
/-- `Prog M s s'`: reached in at least one step. -/
def Prog (M : TM 5) (s s' : SC) : Prop := ∃ n, 0 < n ∧ runS M s n = some s'

theorem runS_trans (M : TM 5) (c d : SC) (a : ℕ) (h : runS M c a = some d) :
    ∀ b : ℕ, runS M c (a + b) = runS M d b := by
  intro b
  induction b with
  | zero => exact h
  | succ b ih =>
    show (runS M c (a + b)).bind (stepS M) = (runS M d b).bind (stepS M)
    rw [ih]

theorem runS_none (M : TM 5) (c : SC) (s : ℕ) (h : runS M c s = none) :
    ∀ m : ℕ, runS M c (s + m) = none := by
  intro m
  induction m with
  | zero => exact h
  | succ m ih =>
    show (runS M c (s + m)).bind (stepS M) = none
    rw [ih]; rfl

theorem Reach.refl (M : TM 5) (s : SC) : Reach M s s := ⟨0, rfl⟩

theorem Reach.trans {M : TM 5} {a b c : SC} (h1 : Reach M a b) (h2 : Reach M b c) : Reach M a c := by
  obtain ⟨n, hn⟩ := h1; obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by rw [runS_trans M a b n hn m]; exact hm⟩

theorem Reach.step {M : TM 5} {a b c : SC} (h1 : stepS M a = some b) (h2 : Reach M b c) : Reach M a c := by
  obtain ⟨m, hm⟩ := h2
  exact ⟨1 + m, by rw [runS_trans M a b 1 h1 m]; exact hm⟩

theorem Reach.of_eq {M : TM 5} {a b : SC} (h : a = b) : Reach M a b := h ▸ Reach.refl M a

theorem Prog.step {M : TM 5} {a b c : SC} (h1 : stepS M a = some b) (h2 : Reach M b c) : Prog M a c := by
  obtain ⟨m, hm⟩ := h2
  exact ⟨1 + m, by omega, by rw [runS_trans M a b 1 h1 m]; exact hm⟩

theorem Prog.trans_reach {M : TM 5} {a b c : SC} (h1 : Prog M a b) (h2 : Reach M b c) : Prog M a c := by
  obtain ⟨n, hn0, hn⟩ := h1; obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by omega, by rw [runS_trans M a b n hn m]; exact hm⟩

theorem Reach.trans_prog {M : TM 5} {a b c : SC} (h1 : Reach M a b) (h2 : Prog M b c) : Prog M a c := by
  obtain ⟨n, hn⟩ := h1; obtain ⟨m, hm0, hm⟩ := h2
  exact ⟨n + m, by omega, by rw [runS_trans M a b n hn m]; exact hm⟩

theorem Prog.reach {M : TM 5} {a b : SC} (h : Prog M a b) : Reach M a b :=
  let ⟨n, _, hn⟩ := h; ⟨n, hn⟩

/-- A configuration that always makes progress to another such configuration never halts. -/
theorem nonhalt_cond {ι : Type} (M : TM 5) (C : ι → SC) (P : ι → Prop)
    (hP : ∀ i, P i → ∃ j, Prog M (C i) (C j) ∧ P j) :
    ∀ t i, P i → runS M (C i) t ≠ none := by
  intro t
  refine Nat.strongRecOn t ?_
  intro t ih i hi ht
  obtain ⟨j, ⟨n, hn0, hn⟩, hj⟩ := hP i hi
  by_cases htn : t < n
  · have := runS_none M (C i) t ht (n - t)
    rw [show t + (n - t) = n by omega, hn] at this
    exact Option.some_ne_none _ this
  · have := runS_trans M (C i) (C j) n hn (t - n)
    rw [show n + (t - n) = t by omega, ht] at this
    exact ih (t - n) (by omega) j hj this.symm

theorem nonhalt_of_reach {M : TM 5} {a b : SC} (h : Reach M a b) (hb : ∀ t, runS M b t ≠ none) :
    ∀ t, runS M a t ≠ none := by
  obtain ⟨n, hn⟩ := h
  intro t ht
  by_cases htn : t < n
  · have := runS_none M a t ht (n - t)
    rw [show t + (n - t) = n by omega, hn] at this
    exact Option.some_ne_none _ this
  · have := runS_trans M a b n hn (t - n)
    rw [show n + (t - n) = t by omega, ht] at this
    exact hb (t - n) this.symm

/-! ### Skelet #10 -/

def M : TM 5 := BB5.skelet10

def app : List Bool → Side → Side
  | [], s => s
  | x :: xs, s => cons x (app xs s)

/-- Head on the first cell of `r` (busycoq `l {{q}}> r`). -/
def rt (q : Fin 5) (l r : Side) : SC := ⟨q, l, r 0, tl r⟩
/-- Head on the first cell of `l` (busycoq `l <{{q}} r`). -/
def lt (q : Fin 5) (l r : Side) : SC := ⟨q, tl l, l 0, r⟩

/-- Zeckendorf-style digit strings (busycoq `dorf`). -/
inductive Dorf : Type
  | zend : Dorf
  | zO : Dorf → Dorf
  | zIO : Dorf → Dorf

open Dorf

def zI : Dorf → Dorf
  | zend => zIO zend
  | zO n => zIO n
  | zIO n => zO (zO (zI n))

def incr : Dorf → Dorf
  | zend => zIO zend
  | zO n => zI n
  | zIO n => zO (zI n)

/-- Right-side counter. -/
def Z : Dorf → Side
  | zend => zeros
  | zO n => cons false (Z n)
  | zIO n => cons true (cons false (Z n))

/-- Left-side counter (sides are read outward from the head). -/
def T : Dorf → Side
  | zend => zeros
  | zO n => app [false, false] (T n)
  | zIO n => app [false, true, false, true] (T n)

def Lf : Dorf → Side
  | zend => zeros
  | zO n => T n
  | zIO n => app [false, true] (T n)

theorem incr_right (n : Dorf) : ∀ l : Side,
    Reach M (rt 1 (cons true l) (Z n)) (lt 3 l (Z (zI n))) := by
  induction n with
  | zend => intro l; iterate 2 refine Reach.step rfl ?_
            exact Reach.refl _ _
  | zO n _ => intro l; iterate 2 refine Reach.step rfl ?_
              exact Reach.refl _ _
  | zIO n ih =>
    intro l
    iterate 2 refine Reach.step rfl ?_
    refine Reach.trans (ih (cons true (cons true l))) ?_
    iterate 2 refine Reach.step rfl ?_
    exact Reach.refl _ _

theorem incr_left (n : Dorf) : ∀ r : Side,
    Reach M (lt 3 (T n) (cons true (cons true r))) (rt 0 (T (zI n)) r) := by
  induction n with
  | zend => intro r; iterate 5 refine Reach.step rfl ?_
            exact Reach.refl _ _
  | zO n _ => intro r; iterate 5 refine Reach.step rfl ?_
              exact Reach.refl _ _
  | zIO n ih =>
    intro r
    iterate 4 refine Reach.step rfl ?_
    refine Reach.trans (ih (cons true (cons true (cons true (cons true r))))) ?_
    iterate 4 refine Reach.step rfl ?_
    exact Reach.refl _ _

/-- The configuration holding counter value `n` (busycoq `D`). -/
def Dc (n : Dorf) : SC := lt 3 (Lf n) (Z (incr n))

theorem incr_D (n : Dorf) : Prog M (Dc n) (Dc (incr n)) := by
  match n with
  | zend =>
    refine Prog.step rfl ?_
    iterate 7 refine Reach.step rfl ?_
    exact Reach.refl _ _
  | zO zend =>
    refine Prog.step rfl ?_
    iterate 7 refine Reach.step rfl ?_
    exact Reach.refl _ _
  | zO (zO n) =>
    refine Prog.step rfl ?_
    iterate 4 refine Reach.step rfl ?_
    refine Reach.trans (incr_right n _) ?_
    refine Reach.step rfl ?_
    exact Reach.refl _ _
  | zO (zIO n) =>
    refine Prog.step rfl ?_
    iterate 3 refine Reach.step rfl ?_
    refine Reach.trans (incr_left n _) ?_
    iterate 5 refine Reach.step rfl ?_
    exact Reach.refl _ _
  | zIO n =>
    refine Prog.step rfl ?_
    refine Reach.step rfl ?_
    refine Reach.trans (incr_left n _) ?_
    refine Reach.step rfl ?_
    refine Reach.trans (incr_right (zI n) _) ?_
    exact Reach.refl _ _

theorem start : Reach M ⟨0, zeros, false, zeros⟩ (Dc zend) := by
  iterate 3 refine Reach.step rfl ?_
  exact Reach.refl _ _

theorem nonhalt : ∀ t, runS M ⟨0, zeros, false, zeros⟩ t ≠ none := by
  refine nonhalt_of_reach start ?_
  intro t
  exact nonhalt_cond M Dc (fun _ => True)
    (fun i _ => ⟨incr i, incr_D i, trivial⟩) t zend trivial

end Sk10Proof

/-- Skelet #10 does not halt from the all-zero tape. -/
theorem solution :
    ∀ t : ℕ, FCP.BusyBeaver.run BB5.skelet10 (FCP.BusyBeaver.init (by omega)) t ≠ none :=
  Sk10Proof.nonhalt_of_S BB5.skelet10 _ ⟨0, Sk10Proof.zeros, false, Sk10Proof.zeros⟩
    Sk10Proof.rep_init Sk10Proof.nonhalt
