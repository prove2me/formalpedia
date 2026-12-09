-- Prove2me | solution 1 for BB5.finned1_nonhalting
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-09T16:28:05.588072+00:00
-- url     : https://prove2.me/submissions/36e6df1a-4d40-412a-906b-28ff876894cd

import Mathlib
import Definitions.hex_06.hex_a4.Def_FCP_BusyBeaver
import Definitions.hex_8d.hex_f5.Def_BB5_Finned1

/-!
# Finned #1 never halts

Lean port of the busycoq proof `verify/Finned1.v` (Kądziołka et al., used by Coq-BB5):
an explicit family of configurations, indexed by natural-number parameters subject to a
linear relation, is closed under one machine step and contains the initial configuration.
The half-tape model and its bridge to `FCP.BusyBeaver.run` follow the accepted Skelet #15 proof.
-/


namespace FinnedProof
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

/-! ## Layer 2: block notation for sides and the closed-set principle -/

/-- `app xs s`: the finite word `xs` (nearest the head first) followed by `s`. -/
def app : List Bool → Side → Side
  | [], s => s
  | x :: xs, s => cons x (app xs s)

/-- `rep xs n s`: `n` copies of `xs` followed by `s`. -/
def rep (xs : List Bool) : ℕ → Side → Side
  | 0, s => s
  | n + 1, s => app xs (rep xs n s)

theorem align01 (n : ℕ) (s : Side) :
    rep [false, true] n (cons false s) = cons false (rep [true, false] n s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show cons false (cons true (rep [false, true] n (cons false s))) = _
    rw [ih]; rfl

/-- `(01)^n 0^∞ = 0 (10)^n 0^∞` (busycoq `align_lpow_const`). -/
theorem align01z (n : ℕ) : rep [false, true] n zeros = cons false (rep [true, false] n zeros) := by
  rw [← align01, cons_zeros]

/-- Closed-set principle: if every member of the family steps to a member, then every run
from a member stays in the family. -/
theorem closed_runS {ι : Type} (M : TM 5) (f : ι → SC)
    (h : ∀ i, ∃ j, stepS M (f i) = some (f j)) (i0 : ι) :
    ∀ t, ∃ j, runS M (f i0) t = some (f j) := by
  intro t
  induction t with
  | zero => exact ⟨i0, rfl⟩
  | succ t ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨k, hk⟩ := h j
    exact ⟨k, by show (runS M (f i0) t).bind (stepS M) = _; rw [hj]; exact hk⟩


end FinnedProof

namespace FinnedProof.F1
open FinnedProof FCP.BusyBeaver

/-- Index set of the closed family (busycoq `Finned1.v`, inductive `I`). -/
inductive I : Type
  | I0 (a b c d : ℕ) (E : 2*a + d = b + c)
  | I1 (a b d : ℕ) (E : 2*a + d + 1 = b)
  | I2 (a b c d : ℕ) (E : 2*a + d + 3 = b + c)
  | I3 (a c d : ℕ) (E : 2*a + d + 3 = c)
  | I4 (a c d : ℕ) (E : 2*a + d + 3 = c)
  | I5 (a b c d : ℕ) (E : 2*a + d = b + c)
  | I6 (a b : ℕ) (E : 2*a + 2 = b)
  | I7 (a b : ℕ) (E : 2*a + 3 = b)
  | I8 (a b d : ℕ) (E : 2*a + 2 = b + 2*d)
  | I9 (a b d : ℕ) (E : 2*a + 1 = b + 2*d)

/-- The configuration encoded by an index (busycoq `f`). -/
def f : I → SC
  | .I0 a b c d _ => ⟨0, rep [true] b (cons false (rep [true] a (zeros))), false, rep [true] c (rep [false, true] d (zeros))⟩
  | .I1 a b d _ => ⟨1, rep [true] b (cons false (rep [true] a (zeros))), false, rep [true, false] d (zeros)⟩
  | .I2 a b c d _ => ⟨2, rep [true] b (cons false (rep [true] a (zeros))), true, rep [true] c (rep [false, true] d (zeros))⟩
  | .I3 a c d _ => ⟨2, rep [true] a (zeros), false, cons true (rep [true] c (rep [false, true] d (zeros)))⟩
  | .I4 a c d _ => ⟨3, cons true (rep [true] a (zeros)), true, rep [true] c (rep [false, true] d (zeros))⟩
  | .I5 a b c d _ => ⟨1, rep [true] b (cons false (rep [true] a (zeros))), true, rep [true] c (rep [false, true] d (zeros))⟩
  | .I6 a b _ => ⟨2, rep [true] b (cons false (rep [true] a (zeros))), false, zeros⟩
  | .I7 a b _ => ⟨3, rep [true] b (cons false (rep [true] a (zeros))), false, zeros⟩
  | .I8 a b d _ => ⟨4, rep [true] b (cons false (rep [true] a (zeros))), true, rep [false, true] d (zeros)⟩
  | .I9 a b d _ => ⟨0, rep [true] b (cons false (rep [true] a (zeros))), true, cons true (rep [false, true] d (zeros))⟩

theorem closed : ∀ i, ∃ j, stepS BB5.finned1 (f i) = some (f j) := by
  intro i
  cases i with
  | I0 a b c d E =>
    cases c with
    | zero =>
        cases d with
        | zero =>
            exact ⟨.I1 a (b + 1) 0 (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
        | succ d =>
            exact ⟨.I1 a (b + 1) (d + 1) (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
    | succ c =>
        exact ⟨.I5 a (b + 1) c d (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
  | I1 a b d E =>
    cases d with
    | zero =>
        exact ⟨.I6 a (b + 1) (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
    | succ d =>
        exact ⟨.I2 a (b + 1) 0 d (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
  | I2 a b c d E =>
    cases b with
    | zero =>
        exact ⟨.I3 a c d (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
    | succ b =>
        exact ⟨.I2 a b (c + 1) d (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
  | I3 a c d E =>
    exact ⟨.I4 a c d (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
  | I4 a c d E =>
    cases c with
    | zero =>
        cases d with
        | zero =>
            exfalso; omega
        | succ d =>
            exfalso; omega
    | succ c =>
        exact ⟨.I5 (a + 1) 0 c d (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
  | I5 a b c d E =>
    cases c with
    | zero =>
        cases d with
        | zero =>
            exact ⟨.I1 a (b + 1) 0 (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
        | succ d =>
            exact ⟨.I1 a (b + 1) (d + 1) (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
    | succ c =>
        exact ⟨.I5 a (b + 1) c d (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
  | I6 a b E =>
    exact ⟨.I7 a (b + 1) (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
  | I7 a b E =>
    cases b with
    | zero =>
        exfalso; omega
    | succ b =>
        exact ⟨.I8 a b 0 (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
  | I8 a b d E =>
    cases b with
    | zero =>
        exact ⟨.I0 0 a 1 d (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
    | succ b =>
        exact ⟨.I9 a b d (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩
  | I9 a b d E =>
    cases b with
    | zero =>
        exfalso; omega
    | succ b =>
        exact ⟨.I8 a b (d + 1) (by omega), by first | rfl | (show some _ = some _; simp only [f, rep, app, align01z, cons_zeros]; rfl)⟩

end FinnedProof.F1



/-- Finned #1 does not halt from the all-zero tape. -/
theorem solution :
    ∀ t : ℕ, FCP.BusyBeaver.run BB5.finned1 (FCP.BusyBeaver.init (by omega)) t ≠ none := by
  intro t
  refine FinnedProof.nonhalt_of_S BB5.finned1 _ (FinnedProof.F1.f (.I0 0 0 0 0 (by omega))) ?_ ?_ t
  · exact ⟨rfl, rfl, fun n => by cases n <;> rfl, fun n => by cases n <;> rfl⟩
  · intro t
    obtain ⟨j, hj⟩ := FinnedProof.closed_runS _ _ FinnedProof.F1.closed _ t
    rw [hj]
    exact Option.some_ne_none _
