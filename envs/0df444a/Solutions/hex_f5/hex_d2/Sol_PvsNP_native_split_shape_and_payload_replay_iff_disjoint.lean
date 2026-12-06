-- Prove2me | solution 1 for PvsNP.native_split_shape_and_payload_replay_iff_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:54:57.284586+00:00
-- url     : https://prove2.me/submissions/65753b28-f594-464e-99fb-a2bd49383e96

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

namespace PvsNP.SplitStackReplay

inductive Move where
  | push
  | pop
  deriving DecidableEq

structure Replay where
  stack : List Bool
  pushes : List Bool
  claims : List Bool
  deriving DecidableEq

def step (s : Replay) : Move → Option Replay
  | .push =>
      match s.pushes with
      | [] => none
      | v :: rest => some ⟨v :: s.stack, rest, s.claims⟩
  | .pop =>
      match s.stack, s.claims with
      | v :: stack, claim :: rest =>
          if v = claim then some ⟨stack, s.pushes, rest⟩ else none
      | _, _ => none

def block (nested : Bool) : List Move :=
  if nested then [.push, .push, .pop, .pop] else [.push, .pop, .push, .pop]

def shape (nesting : List Bool) : List Move :=
  nesting.flatMap block

def payload (bits : List Bool) : List Bool :=
  bits.flatMap (fun v => [v, false])

theorem block_replay (nested v : Bool) (stack pushes claims : List Bool) :
    (block nested).foldlM step ⟨stack, v :: false :: pushes, v :: false :: claims⟩ =
      if nested && v then none else some ⟨stack, pushes, claims⟩ := by
  cases nested <;> cases v <;> rfl

/-- The push and pop value streams coincide. Only the separately prescribed
nesting can cause a mismatch, and it does so exactly at a common one bit. -/
theorem split_replay (u v : List Bool) (equalLength : u.length = v.length)
    (stack : List Bool) :
    (shape u).foldlM step ⟨stack, payload v, payload v⟩ =
      if (true, true) ∈ u.zip v then none else some ⟨stack, [], []⟩ := by
  induction u generalizing v with
  | nil =>
      rcases v with _ | ⟨x, rest⟩
      · simp [shape, payload]
      · simp at equalLength
  | cons x rest ih =>
      rcases v with _ | ⟨y, tail⟩
      · simp at equalLength
      have remaining : rest.length = tail.length := by simpa using equalLength
      simp only [shape, payload, List.flatMap_cons, List.cons_append, List.nil_append,
        List.foldlM_append, block_replay, List.zip_cons_cons]
      have tailReplay := ih tail remaining
      simp only [shape, payload] at tailReplay
      cases x <;> cases y <;> simp [tailReplay]

theorem split_replay_valid_iff (u v : List Bool) (equalLength : u.length = v.length)
    (stack : List Bool) :
    (shape u).foldlM step ⟨stack, payload v, payload v⟩ = some ⟨stack, [], []⟩ ↔
      (true, true) ∉ u.zip v := by
  rw [split_replay u v equalLength stack]
  split <;> simp_all


def alternating : ℕ → List Move
  | 0 => []
  | n + 1 => .push :: .pop :: alternating n

/-- At depth one the pairing is the identity on occurrence ranks. -/
theorem alternating_replay (pushes claims stack : List Bool)
    (sameLength : pushes.length = claims.length) :
    (alternating pushes.length).foldlM step ⟨stack, pushes, claims⟩ =
      if pushes = claims then some ⟨stack, [], []⟩ else none := by
  induction pushes generalizing claims with
  | nil =>
      cases claims with
      | nil => rfl
      | cons x rest => simp at sameLength
  | cons v rest ih =>
      cases claims with
      | nil => simp at sameLength
      | cons w tail =>
          have tailLength : rest.length = tail.length := by simpa using sameLength
          simp only [List.length_cons, alternating, List.foldlM_cons, step]
          by_cases h : v = w
          · subst w
            simp [ih tail tailLength]
          · simp [h]


open Turing.MultiTapeTM.Universal

def symbol (bit : Bool) : Option ℕ :=
  if bit then some 1 else some 0

structure NativeReplay where
  tape : Tape
  pushes : List Bool
  claims : List Bool

def nativeStep (s : NativeReplay) : Move → Option NativeReplay
  | .push =>
      match s.pushes with
      | [] => none
      | b :: rest => some ⟨s.tape.apply (some (symbol b), .pos), rest, s.claims⟩
  | .pop =>
      match s.claims with
      | [] => none
      | claim :: rest =>
          let tape := s.tape.apply (none, .neg)
          if tape.read = symbol claim then some ⟨tape, s.pushes, rest⟩ else none

/-- A successful gadget restores the head and the left tape. Its right tape
differs only in the one or two cells that were explicitly written. -/
def blockTape (t : Tape) (nested : Bool) : Tape :=
  if nested then ⟨t.head, t.left, symbol false :: symbol false :: t.right.tail.tail⟩
  else t.write (symbol false)

theorem native_block_replay (nested v : Bool) (tape : Tape) (pushes claims : List Bool) :
    (block nested).foldlM nativeStep
        ⟨tape, v :: false :: pushes, v :: false :: claims⟩ =
      if nested && v then none else some ⟨blockTape tape nested, pushes, claims⟩ := by
  cases tape
  cases nested <;> cases v <;>
    simp [block, blockTape, nativeStep, symbol, Tape.apply, Tape.move, Tape.write, Tape.read]

/-- Exact replay on the platform work tape, including the final right-side
updates and the correspondence to the source pair condition. -/
theorem native_split_replay (u v : List Bool) (equalLength : u.length = v.length)
    (tape : Tape) :
    (shape u).foldlM nativeStep ⟨tape, payload v, payload v⟩ =
      if (true, true) ∈ u.zip v then none
      else some ⟨u.foldl blockTape tape, [], []⟩ := by
  induction u generalizing v tape with
  | nil =>
      rcases v with _ | ⟨x, rest⟩
      · simp [shape, payload]
      · simp at equalLength
  | cons x rest ih =>
      rcases v with _ | ⟨y, tail⟩
      · simp at equalLength
      have remaining : rest.length = tail.length := by simpa using equalLength
      simp only [shape, payload, List.flatMap_cons, List.cons_append, List.nil_append,
        List.foldlM_append, native_block_replay, List.zip_cons_cons, List.foldl_cons]
      have tailReplay (t : Tape) := ih tail remaining t
      simp only [shape, payload] at tailReplay
      cases x <;> cases y <;> simp [tailReplay]

end PvsNP.SplitStackReplay

theorem solution (u v : List Bool) (sameLength : u.length = v.length)
    (tape : Turing.MultiTapeTM.Universal.Tape) :
    let bitSymbol := fun b : Bool => if b then some (1 : ℕ) else some 0
    let shape := u.flatMap (fun nested => if nested then [true, true, false, false]
      else [true, false, true, false])
    let payload := v.flatMap (fun bit => [bit, false])
    let step := fun (s : Turing.MultiTapeTM.Universal.Tape × List Bool × List Bool) (push : Bool) =>
      if push then
        match s.2.1 with
        | [] => none
        | bit :: rest => some (s.1.apply (some (bitSymbol bit), .pos), rest, s.2.2)
      else
        match s.2.2 with
        | [] => none
        | bit :: rest =>
          let newTape := s.1.apply (none, .neg)
          if newTape.read = bitSymbol bit then some (newTape, s.2.1, rest) else none
    ((shape.foldlM step (tape, payload, payload)).isSome = true) ↔
      (true, true) ∉ u.zip v := by
  let code : PvsNP.SplitStackReplay.Move → Bool
    | .push => true
    | .pop => false
  let repr : PvsNP.SplitStackReplay.NativeReplay →
      Turing.MultiTapeTM.Universal.Tape × List Bool × List Bool :=
    fun s => (s.tape, s.pushes, s.claims)
  dsimp only
  let step := fun (s : Turing.MultiTapeTM.Universal.Tape × List Bool × List Bool) (push : Bool) =>
    if push then
      match s.2.1 with
      | [] => none
      | bit :: rest => some (s.1.apply (some (PvsNP.SplitStackReplay.symbol bit), .pos), rest, s.2.2)
    else
      match s.2.2 with
      | [] => none
      | bit :: rest =>
        let newTape := s.1.apply (none, .neg)
        if newTape.read = PvsNP.SplitStackReplay.symbol bit then some (newTape, s.2.1, rest) else none
  have one (s : PvsNP.SplitStackReplay.NativeReplay) (m : PvsNP.SplitStackReplay.Move) :
      step (repr s) (code m) = (PvsNP.SplitStackReplay.nativeStep s m).map repr := by
    cases m with
    | push =>
      cases h : s.pushes <;> simp [step, repr, code, PvsNP.SplitStackReplay.nativeStep, h]
    | pop =>
      cases h : s.claims with
      | nil => simp [step, repr, code, PvsNP.SplitStackReplay.nativeStep, h]
      | cons bit tail =>
        simp only [step, repr, code, PvsNP.SplitStackReplay.nativeStep, h, Bool.false_eq_true, if_false]
        split <;> rfl
  have replay (ops : List PvsNP.SplitStackReplay.Move) (s : PvsNP.SplitStackReplay.NativeReplay) :
      (ops.map code).foldlM step (repr s) = (ops.foldlM PvsNP.SplitStackReplay.nativeStep s).map repr := by
    induction ops generalizing s with
    | nil => rfl
    | cons op ops ih =>
        simp only [List.map_cons, List.foldlM_cons, one]
        cases PvsNP.SplitStackReplay.nativeStep s op with
        | none => rfl
        | some next => exact ih next
  have shapeCode : (PvsNP.SplitStackReplay.shape u).map code =
      u.flatMap (fun nested => if nested then [true, true, false, false] else [true, false, true, false]) := by
    simp only [PvsNP.SplitStackReplay.shape, List.map_flatMap]
    congr 1
    funext b
    cases b <;> rfl
  change ((u.flatMap _).foldlM step (repr ⟨tape, PvsNP.SplitStackReplay.payload v,
    PvsNP.SplitStackReplay.payload v⟩)).isSome = true ↔ (true, true) ∉ u.zip v
  rw [← shapeCode, replay, PvsNP.SplitStackReplay.native_split_replay u v sameLength tape]
  by_cases h : (true, true) ∈ u.zip v <;> simp [h]
