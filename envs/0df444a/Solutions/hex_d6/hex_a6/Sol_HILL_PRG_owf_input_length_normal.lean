-- Prove2me | solution 1 for HILL.PRG.owf_input_length_normal
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:16:16.358284+00:00
-- url     : https://prove2.me/submissions/121fd27f-e391-4045-8fc6-0d48af49a10f

import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Definitions.hex_49.hex_f4.Def_PricingWithTips3DM_0b2f8d1d07e5b5a6b6ac84b8
import Definitions.hex_81.hex_a1.Def_PricingWithTips3DM_693ce23dec6dc45ed34c4fb1
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.List.Induction
import Mathlib.Data.List.TakeDrop
import Definitions.hex_46.hex_07.Def_PricingWithTips3DM_d8886977e67d59ff4f35de9d
import Definitions.hex_91.hex_23.Def_PricingWithTips3DM_3799fd79c9b0b4d68c438353
import Definitions.hex_23.hex_d5.Def_PricingWithTips3DM_4901b5edb9039a7b71dab674
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-
TM2 subroutines, basic bounds and uniform-tape identities adapted from
kmehltretter82, Prove2Me submission 60ed1103-ce11-4840-9993-39c0c8f7a32d
for HILL.PRG.false_entropy_to_pseudoentropy_with_gap (Apache-2.0).
The parameter reduction and inversion simulation below are specific to normalization.
-/
namespace HILL.PRG.MachineContracts

/-- Escape data bits so a zero at a token boundary terminates a word. -/
def quoteBits (w : Bits) : Bits :=
  w.flatMap (fun b => [true, b])

/-- Every word, including an empty word, pays for one delimiter. -/
def encodeWords (ws : List Bits) : Bits :=
  ws.flatMap (fun w => quoteBits w ++ [false])

/-- A new word-level subroutine compiler; not a finite-alphabet symbol map. -/
def BatchCallsContract : Prop :=
  ∀ (M : Bits → Bits), PolyTimeComputable M →
    ∃ B : Bits → Bits, PolyTimeComputable B ∧
      ∀ (n a : ℕ) (xs : List Bits),
        B (encAdvice n a (encodeWords xs)) =
          encodeWords (xs.map (fun x => M (encAdvice n a x)))

end HILL.PRG.MachineContracts
namespace HILL.PRG.UnpairArithmetic

theorem decode_eq_unpair {t r m : ℕ}
    (hEq : t * t + r = m) (hLe : r ≤ 2 * t) :
    (if r < t then (r, t) else (t, r - t)) = Nat.unpair m := by
  let decoded : ℕ × ℕ := if r < t then (r, t) else (t, r - t)
  have hCode : Nat.pair decoded.1 decoded.2 = m := by
    dsimp [decoded]
    split_ifs with hR
    · simpa only [Nat.pair, Prod.fst, Prod.snd, if_pos hR] using hEq
    · have hSub : ¬ t < r - t := by omega
      simp only [Nat.pair, if_neg hSub]
      omega
  change decoded = Nat.unpair m
  calc
    decoded = Nat.unpair (Nat.pair decoded.1 decoded.2) := by simp
    _ = Nat.unpair m := congrArg Nat.unpair hCode

theorem decoded_sum_le {t r m : ℕ}
    (hEq : t * t + r = m) (hLe : r ≤ 2 * t) :
    let decoded := if r < t then (r, t) else (t, r - t)
    decoded.1 + decoded.2 ≤ m := by
  dsimp only
  rw [decode_eq_unpair hEq hLe]
  exact Nat.unpair_add_le m

theorem state_bounds {t r g m : ℕ}
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    t ≤ m ∧ r ≤ 2 * m ∧ g ≤ 2 * m := by
  have ht : t ≤ t * t := by
    cases t with
    | zero => simp
    | succ t => nlinarith
  constructor
  · omega
  constructor <;> omega

theorem token_step_invariant {t r g m : ℕ}
    (hEq : t * t + r = m) (hGap : r + (g + 1) = 2 * t) :
    t * t + (r + 1) = m + 1 ∧ (r + 1) + g = 2 * t := by
  constructor <;> omega

theorem rollover_invariant {t r m : ℕ}
    (hEq : t * t + r = m) (hR : r = 2 * t) :
    (t + 1) * (t + 1) + 0 = m + 1 ∧ 0 + (r + 2) = 2 * (t + 1) := by
  constructor
  · nlinarith
  · omega

theorem reset_cost_le {t r g m : ℕ}
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    r + 4 ≤ 2 * (m + 1) + 2 := by
  have hr := (state_bounds hEq hGap).2.1
  omega

/-- The budget for n remaining ticks when q tokens have already been processed.
The constant c controls a per-tick allowance of 2*q+c+1. -/
def walkBudget (c q n : ℕ) : ℕ := n * (2 * q + n + c)

theorem walkBudget_zero (c q : ℕ) : walkBudget c q 0 = 0 := by
  simp [walkBudget]

theorem walkBudget_succ (c q n : ℕ) :
    walkBudget c q (n + 1) = 2 * q + c + 1 + walkBudget c (q + 1) n := by
  simp only [walkBudget]
  ring

theorem walkBudget_three_succ (q n : ℕ) :
    walkBudget 3 q (n + 1) = (2 * (q + 1) + 2) + walkBudget 3 (q + 1) n := by
  simp only [walkBudget]
  ring

theorem walkBudget_le_square (c q n : ℕ) :
    walkBudget c q n ≤ (q + n + c) ^ 2 := by
  unfold walkBudget
  nlinarith

theorem walkBudget_from_zero (c n : ℕ) :
    walkBudget c 0 n = n * (n + c) := by
  simp [walkBudget]

end HILL.PRG.UnpairArithmetic


/-! ## Source component: HILL416_UnpairMachine.lean -/

/-!
# A concrete unary decoder for Mathlib's natural pairing

The input bits are ignored; their number is decoded.  The result consists of
two terminated unary fields.  All work counters are stacks of Boolean tokens,
and the machine has a fixed finite set of labels and control states.
-/

set_option backward.isDefEq.respectTransparency.types false

namespace HILL.PRG.UnpairMachine

open Turing StateTransition UnpairArithmetic

noncomputable section

inductive Tape
  | input | root | remainder | gap | first | second | output
  deriving DecidableEq, Fintype

inductive Label
  | walk | reset | clearGap | compare | clearSecond | moveRemainder | moveRoot
  | emitSecond | emitFirst
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (l : Label) : Stmt :=
  .load (fun _ => none) (.goto (fun _ => l))

private def push (t : Tape) (b : Bool) (next : Stmt) : Stmt :=
  .push t (fun _ => b) next

private def token (t : Tape) (next : Stmt) : Stmt := push t true next

/-- Pop one token, remembering only whether the stack was empty. -/
private def has (t : Tape) (empty item : Stmt) : Stmt :=
  .pop t (fun _ b => b) (.branch Option.isSome item empty)

private def program : Label → Stmt
  | .walk =>
    has .input (jump .clearGap)
      (has .gap (token .root (jump .reset))
        (token .remainder (jump .walk)))
  | .reset =>
    has .remainder (token .gap (token .gap (jump .walk)))
      (token .gap (jump .reset))
  | .clearGap => has .gap (jump .compare) (jump .clearGap)
  | .compare =>
    has .root (jump .clearSecond)
      (has .remainder (token .root (jump .moveRoot))
        (token .first (token .second (jump .compare))))
  | .clearSecond => has .second (jump .moveRemainder) (jump .clearSecond)
  | .moveRemainder =>
    has .remainder (push .output false (jump .emitSecond))
      (token .second (jump .moveRemainder))
  | .moveRoot =>
    has .root (push .output false (jump .emitSecond))
      (token .second (jump .moveRoot))
  | .emitSecond =>
    has .second (push .output false (jump .emitFirst))
      (token .output (jump .emitSecond))
  | .emitFirst =>
    has .first (.load (fun _ => none) .halt)
      (token .output (jump .emitFirst))

private abbrev step := TM2.step program

private def unary (n : ℕ) : Bits := List.replicate n true

private def stk (xs : Bits) (t r g a b : ℕ) (out : Bits) : Tape → Bits
  | .input => xs
  | .root => unary t
  | .remainder => unary r
  | .gap => unary g
  | .first => unary a
  | .second => unary b
  | .output => out

private def cfg (l : Label) (xs : Bits) (t r g a b : ℕ) (out : Bits) : Cfg :=
  ⟨some l, none, stk xs t r g a b out⟩

private def done (out : Bits) : Cfg := ⟨none, none, stk [] 0 0 0 0 0 out⟩

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .walk
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n

private def one {x y : Cfg} (h : step x = some y) : Run x y 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def seq {a b c : Cfg} {m n : ℕ}
    (x : Run a b m) (y : Run b c n) : Run a c (m + n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private theorem walk_token (bit : Bool) (xs : Bits) (t r g : ℕ) :
    step (cfg .walk (bit :: xs) t r (g + 1) 0 0 []) =
      some (cfg .walk xs t (r + 1) g 0 0 []) := by
  (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))

private theorem walk_rollover (bit : Bool) (xs : Bits) (t r : ℕ) :
    step (cfg .walk (bit :: xs) t r 0 0 0 []) =
      some (cfg .reset xs (t + 1) r 0 0 0 []) := by
  (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))

private theorem walk_end (t r g : ℕ) :
    step (cfg .walk [] t r g 0 0 []) =
      some (cfg .clearGap [] t r g 0 0 []) := by
  (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))

private def resetRun (xs : Bits) (t r g : ℕ) :
    Run (cfg .reset xs t r g 0 0 [])
      (cfg .walk xs t 0 (g + r + 2) 0 0 []) (r + 1) := by
  induction r generalizing g with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ r ih =>
    have h : step (cfg .reset xs t (r + 1) g 0 0 []) =
        some (cfg .reset xs t r (g + 1) 0 0 []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (g + 1))

private def clearGapRun (t r g a b : ℕ) (out : Bits) :
    Run (cfg .clearGap [] t r g a b out)
      (cfg .compare [] t r 0 a b out) (g + 1) := by
  induction g with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ g ih =>
    have h : step (cfg .clearGap [] t r (g + 1) a b out) =
        some (cfg .clearGap [] t r g a b out) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private theorem unary_append_token (n : ℕ) (out : Bits) :
    unary n ++ true :: out = unary (n + 1) ++ out := by
  simp [unary, List.replicate_add, List.append_assoc]

private def emitFirstRun (a : ℕ) (out : Bits) :
    Run (cfg .emitFirst [] 0 0 0 a 0 out)
      (done (unary a ++ out)) (a + 1) := by
  induction a generalizing out with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ a ih =>
    have h : step (cfg .emitFirst [] 0 0 0 (a + 1) 0 out) =
        some (cfg .emitFirst [] 0 0 0 a 0 (true :: out)) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [unary_append_token, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (true :: out))

private def emitSecondRun (a b : ℕ) (out : Bits) :
    Run (cfg .emitSecond [] 0 0 0 a b out)
      (done (unary a ++ false :: (unary b ++ out))) (a + b + 2) := by
  induction b generalizing out with
  | zero =>
    have h : step (cfg .emitSecond [] 0 0 0 a 0 out) =
        some (cfg .emitFirst [] 0 0 0 a 0 (false :: out)) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [unary, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (emitFirstRun a (false :: out))
  | succ b ih =>
    have h : step (cfg .emitSecond [] 0 0 0 a (b + 1) out) =
        some (cfg .emitSecond [] 0 0 0 a b (true :: out)) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [unary_append_token, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (true :: out))

/-- The two terminated unary fields used by the HILL advice encoding. -/
def pairFields (a b : ℕ) : Bits := encAdvice a b []

/-- Decode the input length, without assuming that its bits are all `true`. -/
def decodeWord (w : Bits) : Bits :=
  pairFields (Nat.unpair w.length).1 (Nat.unpair w.length).2

private def moveRemainderRun (r a b : ℕ) :
    Run (cfg .moveRemainder [] 0 r 0 a b [])
      (done (pairFields a (b + r))) (a + b + 2 * r + 3) := by
  induction r generalizing b with
  | zero =>
    have h : step (cfg .moveRemainder [] 0 0 0 a b []) =
        some (cfg .emitSecond [] 0 0 0 a b [false]) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [pairFields, encAdvice, enc, unary,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (emitSecondRun a b [false])
  | succ r ih =>
    have h : step (cfg .moveRemainder [] 0 (r + 1) 0 a b []) =
        some (cfg .moveRemainder [] 0 r 0 a (b + 1) []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    have hr := seq (one h) (ih (b + 1))
    have hout : b + 1 + r = b + (r + 1) := by omega
    rw [hout] at hr
    exact relax hr (by omega)

private def moveRootRun (t a b : ℕ) :
    Run (cfg .moveRoot [] t 0 0 a b [])
      (done (pairFields a (b + t))) (a + b + 2 * t + 3) := by
  induction t generalizing b with
  | zero =>
    have h : step (cfg .moveRoot [] 0 0 0 a b []) =
        some (cfg .emitSecond [] 0 0 0 a b [false]) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [pairFields, encAdvice, enc, unary,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (emitSecondRun a b [false])
  | succ t ih =>
    have h : step (cfg .moveRoot [] (t + 1) 0 0 a b []) =
        some (cfg .moveRoot [] t 0 0 a (b + 1) []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    have hr := seq (one h) (ih (b + 1))
    have hout : b + 1 + t = b + (t + 1) := by omega
    rw [hout] at hr
    exact relax hr (by omega)

private def clearSecondRun (r a b : ℕ) :
    Run (cfg .clearSecond [] 0 r 0 a b [])
      (cfg .moveRemainder [] 0 r 0 a 0 []) (b + 1) := by
  induction b with
  | zero => exact one (by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update])))
  | succ b ih =>
    have h : step (cfg .clearSecond [] 0 r 0 a (b + 1) []) =
        some (cfg .clearSecond [] 0 r 0 a b []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def compareFields (t r a b : ℕ) : Bits :=
  if r < t then pairFields (a + r) (b + t)
  else pairFields (a + t) (r - t)

private def compareRun (t r a b : ℕ) :
    Run (cfg .compare [] t r 0 a b [])
      (done (compareFields t r a b)) (5 * (t + r) + 2 * a + 2 * b + 10) := by
  induction t generalizing r a b with
  | zero =>
    have h : step (cfg .compare [] 0 r 0 a b []) =
        some (cfg .clearSecond [] 0 r 0 a b []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
    have hr := seq (one h) (seq (clearSecondRun r a b) (moveRemainderRun r a 0))
    apply relax (by simpa [compareFields] using hr)
    omega
  | succ t ih =>
    cases r with
    | zero =>
      have h : step (cfg .compare [] (t + 1) 0 0 a b []) =
          some (cfg .moveRoot [] (t + 1) 0 0 a b []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
      have hr := seq (one h) (moveRootRun (t + 1) a b)
      apply relax (by simpa [compareFields] using hr)
      omega
    | succ r =>
      have h : step (cfg .compare [] (t + 1) (r + 1) 0 a b []) =
          some (cfg .compare [] t r 0 (a + 1) (b + 1) []) := by (simp [cfg, done, program, has, token, push, jump, stk, unary,
    List.replicate_succ, Function.update] <;>
    (funext k; cases k <;> simp [stk, unary, List.replicate_succ, Function.update]))
      have hr := seq (one h) (ih r (a + 1) (b + 1))
      apply relax (by simpa [compareFields, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hr)
      omega

private theorem compareFields_decode (m t r g : ℕ)
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    compareFields t r 0 0 = pairFields (Nat.unpair m).1 (Nat.unpair m).2 := by
  have hp := decode_eq_unpair hEq (show r ≤ 2 * t by omega)
  by_cases hrt : r < t
  · simpa [compareFields, hrt] using
      congrArg (fun p : ℕ × ℕ => pairFields p.1 p.2) hp
  · simpa [compareFields, hrt] using
      congrArg (fun p : ℕ × ℕ => pairFields p.1 p.2) hp

private def finishRun (m t r g : ℕ)
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    Run (cfg .walk [] t r g 0 0 [])
      (done (pairFields (Nat.unpair m).1 (Nat.unpair m).2)) (20 * m + 32) := by
  have hr := seq (one (walk_end t r g))
    (seq (clearGapRun t r g 0 0 []) (compareRun t r 0 0))
  rw [compareFields_decode m t r g hEq hGap] at hr
  apply relax hr
  obtain ⟨ht, hr, hg⟩ := state_bounds hEq hGap
  omega

/-- The work stacks satisfy `t*t+r=m` and `r+g=2*t` after `m` input bits.
The proof consumes the remaining input and then proves the exact output. -/
private def decodeRun (xs : Bits) (m t r g : ℕ)
    (hEq : t * t + r = m) (hGap : r + g = 2 * t) :
    Run (cfg .walk xs t r g 0 0 [])
      (done (pairFields (Nat.unpair (m + xs.length)).1
        (Nat.unpair (m + xs.length)).2))
      ((xs.length + 1) * (20 * (m + xs.length) + 32)) := by
  induction xs generalizing m t r g with
  | nil => simpa using finishRun m t r g hEq hGap
  | cons bit xs ih =>
    obtain ⟨ht, hr, hg⟩ := state_bounds hEq hGap
    have hlen : m + 1 + xs.length = m + (bit :: xs).length := by
      simp [Nat.add_comm, Nat.add_left_comm]
    cases g with
    | zero =>
      obtain ⟨heq', hgap'⟩ := rollover_invariant hEq (show r = 2 * t by omega)
      have hreset := resetRun xs (t + 1) r 0
      simp only [Nat.zero_add] at hreset
      have hrun := seq (one (walk_rollover bit xs t r))
        (seq hreset (ih (m + 1) (t + 1) 0 (r + 2) heq' hgap'))
      rw [hlen] at hrun
      apply relax hrun
      simp only [List.length_cons]
      nlinarith
    | succ g =>
      obtain ⟨heq', hgap'⟩ := token_step_invariant hEq hGap
      have hrun := seq (one (walk_token bit xs t r g))
        (ih (m + 1) t (r + 1) g heq' hgap')
      rw [hlen] at hrun
      apply relax hrun
      simp only [List.length_cons]
      nlinarith

private def time : Polynomial ℕ :=
  (Polynomial.X + 1) * (Polynomial.C 20 * Polynomial.X + Polynomial.C 32)

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) :
    initList machine w = cfg .walk w 0 0 0 0 0 [] := by
  refine cfg_eq (c := initList machine w) (d := cfg .walk w 0 0 0 0 0 []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk, unary]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk, unary]

/-- An explicit finite TM2 machine, with bound `(n+1)*(20*n+32)`,
computes the two unary fields of `Nat.unpair` of the input length. -/
theorem decodeWord_polytime : PolyTimeComputable decodeWord := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((decodeWord w).map id))
    (time.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq, decodeWord, time, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
    Nat.zero_add] using decodeRun w 0 0 0 0 (by omega) (by omega)

@[simp] theorem decodeWord_eq (w : Bits) :
    decodeWord w = encAdvice (Nat.unpair w.length).1 (Nat.unpair w.length).2 [] := rfl

theorem decodeWord_of_length_pair (w : Bits) (a b : ℕ)
    (h : w.length = Nat.pair a b) :
    decodeWord w = encAdvice a b [] := by
  simp [decodeWord, pairFields, h]

end

end HILL.PRG.UnpairMachine
namespace HILL.PRG.HybridTape

theorem mem_cube_length (w : Bits) (n : ℕ) :
    w ∈ cube n ↔ w.length = n := by
  constructor
  · intro hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    exact List.length_ofFn
  · intro hw
    subst n
    exact Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩

theorem cube_nonempty (n : ℕ) : (cube n).Nonempty :=
  ⟨List.replicate n false, (mem_cube_length _ _).2 (List.length_replicate ..)⟩

theorem uniformProb_congr_on {α : Type*} [DecidableEq α]
    (S : Finset α) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x ∈ S, P x ↔ Q x) :
    uniformProb S P = uniformProb S Q := by
  unfold uniformProb
  rw [Finset.filter_congr h]

theorem uniformProb_image_of_injOn {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (hf : Set.InjOn f (S : Set α))
    (P : β → Prop) [DecidablePred P] :
    uniformProb (S.image f) P = uniformProb S (fun x => P (f x)) := by
  have hf' : Set.InjOn f ((S.filter (fun x => P (f x))) : Set α) := by
    intro x hx y hy hxy
    exact hf (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  unfold uniformProb
  rw [Finset.filter_image, Finset.card_image_iff.mpr hf', Finset.card_image_iff.mpr hf]

theorem append_injOn (m n : ℕ) :
    Set.InjOn (fun q : Bits × Bits => q.1 ++ q.2)
      (((cube m).product (cube n)) : Set (Bits × Bits)) := by
  intro x hx y hy hxy
  have hx' := (mem_cube_length x.1 m).1 (Finset.mem_product.mp hx).1
  have hy' := (mem_cube_length y.1 m).1 (Finset.mem_product.mp hy).1
  obtain ⟨hl, hr⟩ := List.append_inj hxy (hx'.trans hy'.symm)
  exact Prod.ext hl hr

theorem cube_append_image (m n : ℕ) :
    ((cube m).product (cube n)).image (fun q : Bits × Bits => q.1 ++ q.2) =
      cube (m + n) := by
  ext w
  constructor
  · intro hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hq
    apply (mem_cube_length _ _).2
    simp only [List.length_append, (mem_cube_length _ _).1 hu, (mem_cube_length _ _).1 hv]
  · intro hw
    have hlen := (mem_cube_length w (m + n)).1 hw
    refine Finset.mem_image.mpr ⟨(w.take m, w.drop m), ?_, List.take_append_drop m w⟩
    apply Finset.mem_product.mpr
    constructor
    · apply (mem_cube_length _ _).2
      simp only [List.length_take, hlen, Nat.min_eq_left (Nat.le_add_right m n)]
    · apply (mem_cube_length _ _).2
      simp only [List.length_drop, hlen, Nat.add_sub_cancel_left]

/-- Two contiguous tape blocks are exactly independent uniform bit strings. -/
theorem uniformProb_split (m n : ℕ) (P : Bits → Bits → Prop)
    [DecidableRel P] :
    uniformProb (cube (m + n)) (fun r => P (r.take m) (r.drop m)) =
      uniformProb ((cube m).product (cube n)) (fun q => P q.1 q.2) := by
  classical
  rw [← cube_append_image m n]
  rw [uniformProb_image_of_injOn _ _ (append_injOn m n)]
  apply uniformProb_congr_on
  intro q hq
  have hlen := (mem_cube_length q.1 m).1 (Finset.mem_product.mp hq).1
  simp only [← hlen, List.take_left, List.drop_left]

theorem uniformProb_product_left {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (hT : T.Nonempty)
    (P : α → Prop) [DecidablePred P] :
    uniformProb (S.product T) (fun q => P q.1) = uniformProb S P := by
  have hfilter : (S.product T).filter (fun q => P q.1) = (S.filter P).product T := by
    ext q
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hs, ht⟩, hp⟩
      exact ⟨⟨hs, hp⟩, ht⟩
    · rintro ⟨⟨hs, hp⟩, ht⟩
      exact ⟨⟨hs, ht⟩, hp⟩
  unfold uniformProb
  rw [hfilter]
  simp only [Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hT.card_ne_zero)

/-- Extra independent padding is irrelevant to an event using only a prefix. -/
theorem uniformProb_take_add (m n : ℕ) (P : Bits → Prop) [DecidablePred P] :
    uniformProb (cube (m + n)) (fun r => P (r.take m)) = uniformProb (cube m) P := by
  have h := uniformProb_split m n (fun x _ => P x)
  exact h.trans (uniformProb_product_left _ _ (cube_nonempty n) P)

/-- The padding identity uses only a bound on the tape length, not its computability. -/
theorem uniformProb_take_of_le (m L : ℕ) (h : m ≤ L)
    (P : Bits → Prop) [DecidablePred P] :
    uniformProb (cube L) (fun r => P (r.take m)) = uniformProb (cube m) P := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  exact uniformProb_take_add m d P

end HILL.PRG.HybridTape
section HILL416_WordCodecs

namespace HILL.PRG.WordCodecs

open MachineContracts CLRS.Chapter34.Turing.PolyBuilder

private def unquoteSpec : StatefulFlatMapSpec Bool Bool Bool where
  initial := false
  action dataBit bit := if dataBit then ([bit], false) else ([], bit)
  finish _ := []

/-- Drop word separators and undo the bit escaping in a framed stream. -/
def unquoteWords : Bits → Bits := rewriteStatefulFlatMap unquoteSpec

theorem unquoteWords_polytime : PolyTimeComputable unquoteWords :=
  ⟨statefulFlatMap_computableInPolyTime unquoteSpec⟩

private theorem unquote_quote (w suffix : Bits) :
    rewriteStatefulFlatMapFrom unquoteSpec false (quoteBits w ++ suffix) =
      w ++ rewriteStatefulFlatMapFrom unquoteSpec false suffix := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    change b :: rewriteStatefulFlatMapFrom unquoteSpec false (quoteBits rest ++ suffix) = _
    rw [ih]
    rfl

theorem unquoteWords_encodeWords (w : List Bits) :
    unquoteWords (encodeWords w) = w.flatten := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [show encodeWords (x :: xs) = quoteBits x ++ false :: encodeWords xs by
      simp [encodeWords, List.append_assoc]]
    change rewriteStatefulFlatMapFrom unquoteSpec false
      (quoteBits x ++ false :: encodeWords xs) = x ++ xs.flatten
    rw [unquote_quote]
    exact congrArg (x ++ ·) ih

private def parameterSpec : StatefulFlatMapSpec Bool Bool Bool where
  initial := true
  action active bit := if active && bit then ([true], true) else ([], false)
  finish _ := []

/-- Read the first unary field. -/
def unaryParameter : Bits → Bits := rewriteStatefulFlatMap parameterSpec

theorem unaryParameter_polytime : PolyTimeComputable unaryParameter :=
  ⟨statefulFlatMap_computableInPolyTime parameterSpec⟩

private theorem parameterSpec_inactive (w : Bits) :
    rewriteStatefulFlatMapFrom parameterSpec false w = [] := by
  induction w with
  | nil => rfl
  | cons b rest ih => exact ih

private theorem parameterSpec_replicate (n : ℕ) (w : Bits) :
    rewriteStatefulFlatMapFrom parameterSpec true (List.replicate n true ++ w) =
      List.replicate n true ++ rewriteStatefulFlatMapFrom parameterSpec true w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (true :: ·) ih

theorem unaryParameter_replicate (n : ℕ) (w : Bits) :
    unaryParameter (List.replicate n true ++ false :: w) = List.replicate n true := by
  unfold unaryParameter rewriteStatefulFlatMap
  change rewriteStatefulFlatMapFrom parameterSpec true
    (List.replicate n true ++ false :: _) = _
  rw [parameterSpec_replicate]
  change List.replicate n true ++ rewriteStatefulFlatMapFrom parameterSpec false _ = _
  simp [parameterSpec_inactive]

theorem unaryParameter_encAdvice (n a : ℕ) (w : Bits) :
    unaryParameter (encAdvice n a w) = List.replicate n true :=
  unaryParameter_replicate n (List.replicate a true ++ false :: w)

private def headerSpec (preserve : Bool) : StatefulFlatMapSpec (Fin 3) Bool Bool where
  initial := 0
  action mode bit :=
    if mode = 2 then (if preserve then [] else [bit], mode)
    else (if preserve then [bit] else [], if bit then mode else mode + 1)
  finish _ := []

/-- Keep one side of the split after the second unary field. -/
def splitAdviceHeader (preserve : Bool) : Bits → Bits :=
  rewriteStatefulFlatMap (headerSpec preserve)

theorem splitAdviceHeader_polytime (preserve : Bool) :
    PolyTimeComputable (splitAdviceHeader preserve) :=
  ⟨statefulFlatMap_computableInPolyTime (headerSpec preserve)⟩

private theorem headerSpec_replicate (preserve : Bool) (mode : Fin 3) (hn : mode ≠ 2)
    (n : ℕ) (w : Bits) :
    rewriteStatefulFlatMapFrom (headerSpec preserve) mode (List.replicate n true ++ w) =
      (if preserve then List.replicate n true else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) mode w := by
  induction n with
  | zero => cases preserve <;> rfl
  | succ n ih =>
    cases preserve <;>
      simp [List.replicate_succ, rewriteStatefulFlatMapFrom, headerSpec, hn] at ih ⊢ <;>
      rw [ih]

private theorem headerSpec_payload (preserve : Bool) (w : Bits) :
    rewriteStatefulFlatMapFrom (headerSpec preserve) 2 w = if preserve then [] else w := by
  induction w with
  | nil => cases preserve <;> rfl
  | cons b rest ih =>
    cases preserve <;>
      simp [rewriteStatefulFlatMapFrom, headerSpec] at ih ⊢ <;>
      rw [ih]

theorem splitAdviceHeader_encAdvice (preserve : Bool) (n a : ℕ) (w : Bits) :
    splitAdviceHeader preserve (encAdvice n a w) = if preserve then encAdvice n a [] else w := by
  unfold splitAdviceHeader rewriteStatefulFlatMap
  change rewriteStatefulFlatMapFrom (headerSpec preserve) 0
    (List.replicate n true ++ false :: (List.replicate a true ++ false :: w)) = _
  rw [headerSpec_replicate preserve 0 (by decide)]
  have hOne :
      rewriteStatefulFlatMapFrom (headerSpec preserve) 0
        (false :: (List.replicate a true ++ false :: w)) =
      (if preserve then [false] else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) 1 (List.replicate a true ++ false :: w) := by
    cases preserve <;> rfl
  have hTwo : rewriteStatefulFlatMapFrom (headerSpec preserve) 1 (false :: w) =
      (if preserve then [false] else []) ++
        rewriteStatefulFlatMapFrom (headerSpec preserve) 2 w := by
    cases preserve <;> rfl
  rw [hOne, headerSpec_replicate preserve 1 (by decide), hTwo, headerSpec_payload]
  cases preserve <;> simp [encAdvice, enc]

/-- Serial calls with the encoded inputs and unframed concatenated outputs. -/
theorem plainBatchCalls_of_batchCalls (hBatch : BatchCallsContract)
    (M : Bits → Bits) (hM : PolyTimeComputable M) :
    ∃ Q : Bits → Bits, PolyTimeComputable Q ∧
      ∀ n a (xs : List Bits),
        Q (encAdvice n a (encodeWords xs)) =
          (xs.map fun x => M (encAdvice n a x)).flatten := by
  obtain ⟨B, ⟨hB⟩, hEq⟩ := hBatch M hM
  obtain ⟨hU⟩ := unquoteWords_polytime
  refine ⟨unquoteWords ∘ B, Turing.TM2Comp.TM2ComputableInPolyTime.comp_scratch hB hU, ?_⟩
  intro n a ws
  rw [Function.comp_apply, hEq n a ws, unquoteWords_encodeWords]

end HILL.PRG.WordCodecs

end HILL416_WordCodecs

section HILL416_RepeatInput

namespace HILL.PRG

open CLRS.Chapter34.Turing.PolyBuilder WordCodecs
open Turing.TM2Comp

private def bitToFrame (b : Bool) : UnaryFrameSym := if b then .tick else .separator
private def frameToBit (s : UnaryFrameSym) : Bool := s == .tick

private theorem frameToBit_bitToFrame (b : Bool) : frameToBit (bitToFrame b) = b := by
  cases b <;> rfl

private def symbolMap {A B : Type} (f : A → B) : LoopBody A B :=
  ⟨fun x => [f x], fun _ => 1, fun _ => by simp⟩

private theorem symbolMap_apply {A B : Type} (f : A → B) (xs : List A) :
    xs.flatMap (symbolMap f).emit = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x :: ·) ih

/-- Concatenate two complete outputs by running both evaluators on the same input. -/
theorem polytime_append {f g : Bits → Bits} (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (fun w => f w ++ g w) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let encoder := boundedLoop_computableInPolyTime (symbolMap bitToFrame)
  let decoder := boundedLoop_computableInPolyTime (symbolMap frameToBit)
  let left := Classical.choice (TM2ComputableInPolyTime.comp_scratch F encoder)
  let right := Classical.choice (TM2ComputableInPolyTime.comp_scratch G encoder)
  let pair := unaryFrameSameInputConcat_computableInPolyTime left right
  have full := TM2ComputableInPolyTime.comp_scratch pair decoder
  have hRound (w : Bits) : (w.map bitToFrame).map frameToBit = w := by
    simp [List.map_map, Function.comp_def, frameToBit_bitToFrame]
  simpa only [Levin2003.PolyTimeComputable, Function.comp_def, symbolMap_apply, List.map_append, hRound]
    using full

theorem polytime_comp {f g : Bits → Bits} (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (g ∘ f) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact TM2ComputableInPolyTime.comp_scratch F G

private def terminateSpec : StatefulFlatMapSpec Unit Bool Bool where
  initial := ()
  action _ b := ([b], ())
  finish _ := [false]

private theorem terminateSpec_apply (w : Bits) :
    rewriteStatefulFlatMap terminateSpec w = w ++ [false] := by
  unfold rewriteStatefulFlatMap
  induction w with
  | nil => rfl
  | cons b rest ih =>
    change b :: rewriteStatefulFlatMapFrom terminateSpec () rest = b :: (rest ++ [false])
    exact congrArg (b :: ·) ih

theorem polytime_append_false : PolyTimeComputable (fun w : Bits => w ++ [false]) := by
  have he : PolyTimeComputable (rewriteStatefulFlatMap terminateSpec) :=
    ⟨statefulFlatMap_computableInPolyTime terminateSpec⟩
  exact (funext terminateSpec_apply) ▸ he

def unaryField (T : ℕ → ℕ) (w : Bits) : Bits :=
  List.replicate (T (unaryParameter w).length) true ++ [false]

theorem unaryField_polytime {T : ℕ → ℕ} (hT : PTimeParam T) :
    PolyTimeComputable (unaryField T) :=
  polytime_comp (polytime_comp unaryParameter_polytime hT.2) polytime_append_false

theorem unaryField_encAdvice (T : ℕ → ℕ) (n a : ℕ) (x : Bits) :
    unaryField T (encAdvice n a x) = List.replicate (T n) true ++ [false] := by
  simp only [unaryField, unaryParameter_encAdvice, List.length_replicate]

/-- Attach the computed block width and count to an input, ahead of its original header. -/
def prepareRepeatInput (T k : ℕ → ℕ) (w : Bits) : Bits :=
  unaryField T w ++ unaryField k w ++ w

theorem prepareRepeatInput_polytime {T k : ℕ → ℕ} (hT : PTimeParam T) (hk : PTimeParam k) :
    PolyTimeComputable (prepareRepeatInput T k) := by
  have hid : PolyTimeComputable (id : Bits → Bits) :=
    ⟨Turing.idComputableInPolyTime (id : Bits → List Bool)⟩
  exact polytime_append (polytime_append (unaryField_polytime hT) (unaryField_polytime hk)) hid

theorem prepareRepeatInput_encAdvice (T k : ℕ → ℕ) (n a : ℕ) (x : Bits) :
    prepareRepeatInput T k (encAdvice n a x) = encAdvice (T n) (k n) (encAdvice n a x) := by
  simp only [prepareRepeatInput, unaryField, unaryParameter_encAdvice, List.length_replicate]
  simp [encAdvice, enc, List.append_assoc]

end HILL.PRG

end HILL416_RepeatInput

section HILL416_BlockFormatter

set_option backward.isDefEq.respectTransparency.types false

namespace HILL.PRG.BlockFormatter

open Turing StateTransition MachineContracts

noncomputable section

inductive Tape
  | input | widthA | widthB | count | outRev | output
  deriving DecidableEq, Fintype

inductive HeaderField
  | width | count | parameter | advice
  deriving DecidableEq, Fintype

inductive Label
  | read (field : HeaderField)
  | next (side : Bool)
  | block (side : Bool)
  | clearInput | clearA | clearB | reverseOutput
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (label : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => label))

private def write (t : Tape) (b : Bool) (next : Stmt) : Stmt := .push t (fun _ => b) next

private def pop (t : Tape) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  .pop t (fun _ b => b)
    (.branch Option.isSome (.branch (fun b => b.getD false) (bit true) (bit false)) empty)

private def has (t : Tape) (empty item : Stmt) : Stmt := pop t empty (fun _ => item)

private def active (side : Bool) : Tape := if side then .widthB else .widthA

private def afterHeader : HeaderField → Label
  | .width => .read .count
  | .count => .read .parameter
  | .parameter => .read .advice
  | .advice => .next false

private def readTrue : HeaderField → Stmt
  | .width => write .widthA true (jump (.read .width))
  | .count => write .count true (jump (.read .count))
  | .parameter => write .outRev true (jump (.read .parameter))
  | .advice => write .outRev true (jump (.read .advice))

private def readEnd (field : HeaderField) : Stmt :=
  match field with
  | .width | .count => jump (afterHeader field)
  | .parameter | .advice => write .outRev false (jump (afterHeader field))

private def emitBit (b : Bool) (next : Stmt) : Stmt :=
  write .outRev true (write .outRev b next)

private def program : Label → Stmt
  | .read field => pop .input (readEnd field) (fun b => if b then readTrue field else readEnd field)
  | .next s => has .count (jump .clearInput) (jump (.block s))
  | .block s =>
    has (active s) (write .outRev false (jump (.next !s)))
      (write (active !s) true
        (pop .input (emitBit false (jump (.block s))) (fun b => emitBit b (jump (.block s)))))
  | .clearInput => has .input (jump .clearA) (jump .clearInput)
  | .clearA => has .widthA (jump .clearB) (jump .clearA)
  | .clearB => has .widthB (jump .reverseOutput) (jump .clearB)
  | .reverseOutput =>
    pop .outRev (.load (fun _ => none) .halt) (fun b => write .output b (jump .reverseOutput))

private abbrev step := TM2.step program

private def stk (input a b count rev out : Bits) : Tape → Bits
  | .input => input
  | .widthA => a
  | .widthB => b
  | .count => count
  | .outRev => rev
  | .output => out

private def cfg (l : Label) (input a b count rev out : Bits) : Cfg :=
  ⟨some l, none, stk input a b count rev out⟩

private def done (out : Bits) : Cfg := ⟨none, none, stk [] [] [] [] [] out⟩

private def bankCfg (l : Label) (side : Bool) (input live spare count rev : Bits) : Cfg :=
  if side then cfg l input spare live count rev [] else cfg l input live spare count rev []

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .read .width
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n

private def one {x y : Cfg} (h : step x = some y) : Run x y 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def seq {a b c : Cfg} {m n : ℕ} (x : Run a b m) (y : Run b c n) : Run a c (m+n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private theorem read_width (xs a b count rev out : Bits) :
    step (cfg (.read .width) (true :: xs) a b count rev out) =
      some (cfg (.read .width) xs (true :: a) b count rev out) := by
  (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem read_count (xs a b count rev out : Bits) :
    step (cfg (.read .count) (true :: xs) a b count rev out) =
      some (cfg (.read .count) xs a b (true :: count) rev out) := by
  (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem copy_header (field : HeaderField) (hf : field = .parameter ∨ field = .advice)
    (xs a b count rev out : Bits) :
    step (cfg (.read field) (true :: xs) a b count rev out) =
      some (cfg (.read field) xs a b count (true :: rev) out) := by
  rcases hf with rfl | rfl <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem finish_header (field : HeaderField) (xs a b count rev out : Bits) :
    step (cfg (.read field) (false :: xs) a b count rev out) =
      some (cfg (afterHeader field) xs a b count
        (if field = .parameter ∨ field = .advice then false :: rev else rev) out) := by
  cases field <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem finish_missing_header (field : HeaderField) (a b count rev out : Bits) :
    step (cfg (.read field) [] a b count rev out) =
      some (cfg (afterHeader field) [] a b count
        (if field = .parameter ∨ field = .advice then false :: rev else rev) out) := by
  cases field <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem start_block (side : Bool) (input activeWidth inactiveWidth count rev : Bits) :
    step (bankCfg (.next side) side input activeWidth inactiveWidth (true :: count) rev) =
      some (bankCfg (.block side) side input activeWidth inactiveWidth count rev) := by
  cases side <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem emit_block_bit (side : Bool) (input live spare count rev : Bits) :
    step (bankCfg (.block side) side input (true :: live) spare count rev) =
      some (bankCfg (.block side) side input.tail live (true :: spare) count (input.headD false :: true :: rev)) := by
  cases side <;> cases input with
  | nil => (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
  | cons b xs => cases b <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem end_block (side : Bool) (input spare count rev : Bits) :
    step (bankCfg (.block side) side input [] spare count rev) =
      some (bankCfg (.next !side) (!side) input spare [] count (false :: rev)) := by
  cases side <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def unary : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => let q := unary xs; (q.1 + 1, q.2)

private theorem unary_size (x : Bits) : (unary x).1 + (unary x).2.length ≤ x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases b <;> simp [unary]
    omega

private theorem unary_field (t : ℕ) (x : Bits) :
    unary (List.replicate t true ++ false :: x) = (t, x) := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, unary, ih]

private theorem move_true (n : ℕ) (tail : Bits) :
    List.replicate n true ++ true :: tail = true :: (List.replicate n true ++ tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private def readWidthRun (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read .width) xs a b count rev out)
      (cfg (.read .count) q.2 (List.replicate q.1 true ++ a) b count rev out) (q.1+1) := by
  induction xs generalizing a with
  | nil => exact one (finish_missing_header .width a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => exact one (finish_header .width xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (read_width xs a b count rev out)) (ih (true :: a))

private def readCountRun (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read .count) xs a b count rev out)
      (cfg (.read .parameter) q.2 a b (List.replicate q.1 true ++ count) rev out) (q.1+1) := by
  induction xs generalizing count with
  | nil => exact one (finish_missing_header .count a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => exact one (finish_header .count xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (read_count xs a b count rev out)) (ih (true :: count))

private def copyHeaderRun (field : HeaderField) (hf : field = .parameter ∨ field = .advice)
    (xs a b count rev out : Bits) :
    let q := unary xs
    Run (cfg (.read field) xs a b count rev out)
      (cfg (afterHeader field) q.2 a b count (false :: (List.replicate q.1 true ++ rev)) out) (q.1+1) := by
  induction xs generalizing rev with
  | nil => simpa [unary, hf] using one (finish_missing_header field a b count rev out)
  | cons bit xs ih =>
    cases bit with
    | false => simpa [unary, hf] using one (finish_header field xs a b count rev out)
    | true =>
      simpa only [unary, List.replicate_succ, List.cons_append, move_true, Nat.add_comm 1 ((unary xs).1+1)] using
        seq (one (copy_header field hf xs a b count rev out)) (ih (true :: rev))

/-- Take exactly `width` bits, supplying zeroes when a malformed input ends early. -/
private def readBlock : ℕ → Bits → Bits × Bits
  | 0, xs => ([], xs)
  | n + 1, xs =>
    let remaining := readBlock n xs.tail
    (xs.headD false :: remaining.1, remaining.2)

private theorem readBlock_length (n : ℕ) (xs : Bits) : (readBlock n xs).1.length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [readBlock, ih]

private theorem readBlock_rest_length (n : ℕ) (xs : Bits) : (readBlock n xs).2.length ≤ xs.length := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    exact (ih xs.tail).trans (by cases xs <;> simp)

private theorem readBlock_append (xs tail : Bits) :
    readBlock xs.length (xs ++ tail) = (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [readBlock, ih]

private def blockRun (side : Bool) (n : ℕ) (xs spare count rev : Bits) :
    let q := readBlock n xs
    Run (bankCfg (.block side) side xs (List.replicate n true) spare count rev)
      (bankCfg (.next !side) (!side) q.2 (List.replicate n true ++ spare) [] count
        (false :: (quoteBits q.1).reverse ++ rev)) (n+1) := by
  induction n generalizing xs spare rev with
  | zero => exact one (end_block side xs spare count rev)
  | succ n ih =>
    simpa [readBlock, quoteBits, List.flatMap_cons, List.reverse_append, List.replicate_succ,
      move_true, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one (emit_block_bit side xs (List.replicate n true) spare count rev))
        (ih xs.tail (true :: spare) (xs.headD false :: true :: rev))

private def drainInput (xs a b acc : Bits) :
    Run (cfg .clearInput xs a b [] acc []) (cfg .clearA [] a b [] acc []) (xs.length+1) := by
  induction xs with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearInput (bit::xs) a b [] acc []) =
        some (cfg .clearInput xs a b [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def drainA (a b acc : Bits) :
    Run (cfg .clearA [] a b [] acc []) (cfg .clearB [] [] b [] acc []) (a.length+1) := by
  induction a with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearA [] (bit::xs) b [] acc []) =
        some (cfg .clearA [] xs b [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def drainB (b acc : Bits) :
    Run (cfg .clearB [] [] b [] acc []) (cfg .reverseOutput [] [] [] [] acc []) (b.length+1) := by
  induction b with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .clearB [] [] (bit::xs) [] acc []) =
        some (cfg .clearB [] [] xs [] acc []) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [Nat.add_comm, Nat.add_left_comm] using seq (one h) ih

private def finalize (acc out : Bits) :
    Run (cfg .reverseOutput [] [] [] [] acc out) (done (acc.reverse ++ out)) (acc.length+1) := by
  induction acc generalizing out with
  | nil => exact one (by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update])))
  | cons bit xs ih =>
    have h : step (cfg .reverseOutput [] [] [] [] (bit::xs) out) =
        some (cfg .reverseOutput [] [] [] [] xs (bit::out)) := by cases bit <;> (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (one h) (ih (bit::out))

private def noMoreBlocks (side : Bool) (n : ℕ) (xs acc : Bits) :
    Run (bankCfg (.next side) side xs (List.replicate n true) [] [] acc)
      (done acc.reverse) (xs.length + n + acc.length + 5) := by
  cases side with
  | false =>
    let w := List.replicate n true
    have h : step (cfg (.next false) xs w [] [] acc []) =
        some (cfg .clearInput xs w [] [] acc []) := by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [bankCfg, w, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (seq (seq (seq (one h) (drainInput xs w [] acc)) (drainA w [] acc))
        (drainB [] acc)) (finalize acc [])
  | true =>
    let w := List.replicate n true
    have h : step (cfg (.next true) xs [] w [] acc []) =
        some (cfg .clearInput xs [] w [] acc []) := by (simp [cfg, done, bankCfg, program, active, has, pop, write, jump, emitBit,
    readTrue, readEnd, afterHeader, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
    simpa [bankCfg, w, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      seq (seq (seq (seq (one h) (drainInput xs [] w acc)) (drainA [] w acc))
        (drainB w acc)) (finalize acc [])

private def blocks (width : ℕ) : ℕ → Bits → List Bits
  | 0, _ => []
  | count + 1, xs =>
    let q := readBlock width xs
    q.1 :: blocks width count q.2

private theorem blocks_flatten (width : ℕ) (ws : List Bits)
    (h : ∀ x ∈ ws, x.length = width) :
    blocks width ws.length ws.flatten = ws := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    have hRead := readBlock_append x xs.flatten
    rw [hx] at hRead
    simp [blocks, hRead, ht]

private theorem quote_length (w : Bits) : (quoteBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    simp [quoteBits, Nat.mul_succ, Nat.add_comm]
    omega

private def blocksRun (side : Bool) (width count : ℕ) (xs acc : Bits) :
    Run (bankCfg (.next side) side xs (List.replicate width true) []
        (List.replicate count true) acc)
      (done (acc.reverse ++ encodeWords (blocks width count xs)))
      (count * (3*width+3) + xs.length + width + acc.length + 5) := by
  induction count generalizing side xs acc with
  | zero => simpa [blocks, encodeWords] using noMoreBlocks side width xs acc
  | succ count ih =>
    let q := readBlock width xs
    let acc' := false :: (quoteBits q.1).reverse ++ acc
    let counter := List.replicate count true
    have first := one (start_block side xs (List.replicate width true) [] counter acc)
    have middle : Run (bankCfg (.block side) side xs (List.replicate width true) [] counter acc)
        (bankCfg (.next !side) (!side) q.2 (List.replicate width true) [] counter acc') (width+1) := by
      simpa only [List.append_nil] using blockRun side width xs [] counter acc
    have hSize : acc'.length = acc.length + 2*width + 1 := by
      simp [acc', q, quote_length, readBlock_length, Nat.add_comm]
    have hOut : acc'.reverse = acc.reverse ++ quoteBits q.1 ++ [false] := by
      simp [acc', List.reverse_cons, List.reverse_append]
    have hRest : q.2.length ≤ xs.length := readBlock_rest_length width xs
    have hb :
        (1 + (width + 1)) + (count * (3*width+3) + q.2.length + width + acc'.length + 5) ≤
          (count+1) * (3*width+3) + xs.length + width + acc.length + 5 := by
      rw [Nat.add_mul, Nat.one_mul, hSize]
      omega
    simpa [blocks, encodeWords, counter, q, hOut, List.append_assoc, List.replicate_succ] using
      relax (seq (seq first middle) (ih (!side) q.2 acc')) hb


/-- Frame a fixed number of fixed-width seed words. The first two unary fields
give the width and count, and the next two are passed to the batch evaluator. -/
def format : Bits → Bits := fun w =>
  let t := unary w
  let k := unary t.2
  let n := unary k.2
  let a := unary n.2
  encAdvice n.1 a.1 (encodeWords (blocks t.1 k.1 a.2))

private def time : Polynomial ℕ :=
  ((Polynomial.X : Polynomial ℕ) + 1) * (Polynomial.C 3 * Polynomial.X + Polynomial.C 12)

set_option maxHeartbeats 1500000 in
private def formatRun (w : Bits) :
    Run (cfg (.read .width) w [] [] [] [] []) (done (format w)) (time.eval w.length) := by
  let T := unary w
  let K := unary T.2
  let N := unary K.2
  let A := unary N.2
  let revN := false :: List.replicate N.1 true
  let revA := false :: (List.replicate A.1 true ++ revN)
  have r₁ : Run (cfg (.read .width) w [] [] [] [] [])
      (cfg (.read .count) T.2 (List.replicate T.1 true) [] [] [] []) (T.1+1) := by
    simpa only [List.append_nil] using readWidthRun w [] [] [] [] []
  have r₂ : Run (cfg (.read .count) T.2 (List.replicate T.1 true) [] [] [] [])
      (cfg (.read .parameter) K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] [])
      (K.1+1) := by
    simpa only [List.append_nil] using readCountRun T.2 (List.replicate T.1 true) [] [] [] []
  have r₃ : Run (cfg (.read .parameter) K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] [])
      (cfg (.read .advice) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN [])
      (N.1+1) := by
    simpa only [afterHeader, N, revN, List.append_nil] using copyHeaderRun .parameter (Or.inl rfl)
      K.2 (List.replicate T.1 true) [] (List.replicate K.1 true) [] []
  have r₄ : Run (cfg (.read .advice) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN [])
      (bankCfg (.next false) false A.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revA)
      (A.1+1) :=
    copyHeaderRun .advice (Or.inr rfl) N.2 (List.replicate T.1 true) [] (List.replicate K.1 true) revN []
  have hAppend (out : Bits) : revA.reverse ++ out = encAdvice N.1 A.1 out := by
    simp [encAdvice, enc, revA, revN, List.reverse_cons, List.reverse_append, List.append_assoc]
  have r₅ : Run (bankCfg (.next false) false A.2 (List.replicate T.1 true) []
        (List.replicate K.1 true) revA)
      (done (format w)) (K.1*(3*T.1+3) + A.2.length + T.1 + revA.length + 5) := by
    simpa only [format, T, K, N, A, hAppend] using blocksRun false T.1 K.1 A.2 revA
  have hT : T.1 + T.2.length ≤ w.length := unary_size w
  have hK : K.1 + K.2.length ≤ T.2.length := unary_size T.2
  have hN : N.1 + N.2.length ≤ K.2.length := unary_size K.2
  have hA : A.1 + A.2.length ≤ N.2.length := unary_size N.2
  have hLen : revA.length = N.1 + A.1 + 2 := by
    simp [revA, revN, Nat.add_comm]
    omega
  have hProd : K.1*(3*T.1+3) ≤ w.length*(3*w.length+3) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine relax (seq (seq (seq (seq r₁ r₂) r₃) r₄) r₅) ?_
  simp only [time, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C]
  calc
    _ ≤ w.length * (3*w.length+3) + 4*w.length + 11 := by omega
    _ ≤ _ := by nlinarith

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) : initList machine w = cfg (.read .width) w [] [] [] [] [] := by
  refine cfg_eq (c := initList machine w) (d := cfg (.read .width) w [] [] [] [] []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk]

theorem format_polytime : PolyTimeComputable format := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((format w).map id))
    (time.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq] using formatRun w

theorem format_encAdvice (t n a : ℕ) (ws : List Bits)
    (hLen : ∀ w ∈ ws, w.length = t) :
    format (encAdvice t ws.length (encAdvice n a ws.flatten)) =
      encAdvice n a (encodeWords ws) := by
  simp only [format, encAdvice, enc, unary_field]
  rw [blocks_flatten t ws hLen]

/-- A single-block request keeps the requested prefix and drops the surplus bits. -/
theorem format_prefix (t n a : ℕ) (w : Bits) (h : t ≤ w.length) :
    format (encAdvice t 1 (encAdvice n a w)) =
      encAdvice n a (encodeWords [w.take t]) := by
  simp only [format, encAdvice, enc, unary_field, blocks]
  have ht : (w.take t).length = t := by simp [List.length_take, Nat.min_eq_left h]
  have hRead := readBlock_append (w.take t) (w.drop t)
  rw [ht, List.take_append_drop] at hRead
  rw [hRead]

end

end HILL.PRG.BlockFormatter

end HILL416_BlockFormatter

namespace HILL.PRG

open WordCodecs CLRS.Chapter34.Turing.PolyBuilder

private def constantWordSpec (xs : Bits) : StatefulFlatMapSpec Unit Bool Bool where
  initial := ()
  action _ _ := ([], ())
  finish _ := xs

private theorem constantWord_apply (xs w : Bits) :
    rewriteStatefulFlatMap (constantWordSpec xs) w = xs := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem polytime_constWord (xs : Bits) : PolyTimeComputable (fun _ : Bits => xs) :=
  (funext (constantWord_apply xs)) ▸ ⟨statefulFlatMap_computableInPolyTime (constantWordSpec xs)⟩

theorem polytime_idWord : PolyTimeComputable (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime id⟩

/-- Remove one terminated unary field. -/
def dropUnary (w : Bits) : Bits := splitAdviceHeader false (false :: w)

theorem dropUnary_polytime : PolyTimeComputable dropUnary :=
  polytime_comp (polytime_append (polytime_constWord [false]) polytime_idWord)
    (splitAdviceHeader_polytime false)

theorem dropUnary_replicate (p : ℕ) (w : Bits) :
    dropUnary (List.replicate p true ++ false :: w) = w :=
  splitAdviceHeader_encAdvice false 0 p w

theorem dropUnary_encAdvice (n a : ℕ) (w : Bits) :
    dropUnary (encAdvice n a w) = List.replicate a true ++ false :: w :=
  dropUnary_replicate n (List.replicate a true ++ false :: w)

/-- Keep the requested number of bits of the payload, with the width in the first field. -/
def takeUnary (w : Bits) : Bits :=
  unquoteWords (splitAdviceHeader false
    (BlockFormatter.format (unaryParameter w ++ [false, true, false, false, false] ++ dropUnary w)))

theorem takeUnary_polytime : PolyTimeComputable takeUnary :=
  polytime_comp (polytime_comp (polytime_comp
    (polytime_append (polytime_append unaryParameter_polytime
      (polytime_constWord [false, true, false, false, false])) dropUnary_polytime)
    BlockFormatter.format_polytime) (splitAdviceHeader_polytime false)) unquoteWords_polytime

theorem takeUnary_replicate (j : ℕ) (w : Bits) (h : j ≤ w.length) :
    takeUnary (List.replicate j true ++ false :: w) = w.take j := by
  simp only [takeUnary, unaryParameter_replicate, dropUnary_replicate]
  rw [show List.replicate j true ++ [false, true, false, false, false] ++ w =
    encAdvice j 1 (encAdvice 0 0 w) by simp [encAdvice, enc, List.append_assoc]]
  rw [BlockFormatter.format_prefix j 0 0 w h]
  simp only [splitAdviceHeader_encAdvice, Bool.false_eq_true, if_false,
    unquoteWords_encodeWords, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem isPoly_of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : IsPoly g) : IsPoly f := by
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, fun n => (h n).trans (hc n)⟩

/-- A fixed pair of bounded integers still fits in polynomially many unary symbols. -/
theorem isPoly_pair {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => Nat.pair (p n) (q n)) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  let d := max u v
  let a := (2*d+1)^2
  let e := max (max (2*d) a) (Nat.pair (p 0) (q 0))
  refine ⟨e, ?_⟩
  intro n
  by_cases hn : n = 0
  · rw [hn]
    exact (le_max_right _ _).trans (Nat.le_add_left _ _)
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have hUD : u ≤ d := le_max_left _ _
  have hVD : v ≤ d := le_max_right _ _
  have hpD : p n ≤ d*n^d+d :=
    (hu n).trans (Nat.add_le_add (Nat.mul_le_mul hUD (Nat.pow_le_pow_right hn0 hUD)) hUD)
  have hqD : q n ≤ d*n^d+d :=
    (hv n).trans (Nat.add_le_add (Nat.mul_le_mul hVD (Nat.pow_le_pow_right hn0 hVD)) hVD)
  have hmax : max (p n) (q n) + 1 ≤ (2*d+1)*n^d := by
    calc
      _ ≤ (d*n^d+d) + 1 := Nat.add_le_add_right (max_le hpD hqD) 1
      _ ≤ d*n^d + (d+1)*n^d := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn0)) _
      _ = _ := by ring
  have ha : a ≤ e := (le_max_right _ _).trans (le_max_left _ _)
  have he' : 2*d ≤ e := (le_max_left (2*d) a).trans (le_max_left _ _)
  have he : d*2 ≤ e := by simpa only [Nat.mul_comm d 2] using he'
  calc
    _ ≤ (max (p n) (q n) + 1)^2 := (Nat.pair_lt_max_add_one_sq _ _).le
    _ ≤ ((2*d+1)*n^d)^2 := Nat.pow_le_pow_left hmax _
    _ = a * n^(d*2) := by rw [mul_pow, ← pow_mul]
    _ ≤ e*n^e := Nat.mul_le_mul ha (Nat.pow_le_pow_right hn0 he)
    _ ≤ _ := Nat.le_add_right _ _
theorem uniformProb_eq_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (e : α → Prop) [DecidablePred e] :
    uniformProb S e = (∑ x ∈ S, if e x then (1 : ℝ) else 0) / S.card := by
  simp [uniformProb]

theorem uniformProb_product_average {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (e : α → β → Prop) [∀ x, DecidablePred (e x)] :
    uniformProb (S ×ˢ T) (fun p => e p.1 p.2) =
      (∑ x ∈ S, uniformProb T (e x)) / S.card := by
  simp only [uniformProb_eq_sum, Finset.sum_product, Finset.card_product, Nat.cast_mul,
    Finset.sum_div, div_div, mul_comm]

theorem idPTimeParam : PTimeParam id := by
  refine ⟨⟨1, by decide, ?_⟩, ?_⟩
  · intro n hn
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    simp only [id_eq, Nat.cast_one, pow_one, one_mul]
    exact ⟨(div_le_one_of_le₀ hn' (zero_le_one.trans hn')).trans hn', le_rfl⟩
  · let body : LoopBody Bool Bool := ⟨fun _ => [true], fun _ => 1, fun _ => by simp⟩
    have he (w : Bits) : w.flatMap body.emit = List.replicate w.length true := by
      induction w with
      | nil => rfl
      | cons b w ih =>
        rw [List.length_cons, List.replicate_succ]
        exact congrArg (true :: ·) ih
    exact (funext he) ▸ (show PolyTimeComputable (fun w : Bits => w.flatMap body.emit) from
      ⟨boundedLoop_computableInPolyTime body⟩)
theorem ptimeParamIsPoly : ∀ k, PTimeParam k → IsPoly k := by
  intro k hk
  obtain ⟨c, _, hc⟩ := hk.1
  let d := max (k 0) c
  refine ⟨d, fun n => ?_⟩
  by_cases hn : n = 0
  · rw [hn]
    exact (le_max_left _ _).trans (Nat.le_add_left _ _)
  · have hn' : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hu : k n ≤ c*n^c := by
      apply Nat.cast_le (α := ℝ) |>.mp
      simpa only [Nat.cast_mul, Nat.cast_pow] using (hc n hn').2
    exact hu.trans ((Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right hn'
      (le_max_right _ _))).trans (Nat.le_add_right _ _))
end HILL.PRG

namespace HILL.PRG.Normalize

def shrink (n : ℕ) : ℕ := (Nat.unpair n).1 + (Nat.unpair n).2

def scale : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => shrink (scale k n)

theorem shrink_bounds (n : ℕ) :
    n + 1 ≤ (shrink n + 1)^2 ∧ (shrink n)^2 ≤ 4*n := by
  suffices ∀ x y : ℕ, Nat.pair x y + 1 ≤ (x+y+1)^2 ∧ (x+y)^2 ≤ 4 * Nat.pair x y by
    simpa only [Nat.pair_unpair, shrink] using this (Nat.unpair n).1 (Nat.unpair n).2
  intro x y
  constructor
  · exact (Nat.pair_lt_max_add_one_sq x y).trans_le
      (Nat.pow_le_pow_left (by omega) _)
  · have h := Nat.max_sq_add_min_le_pair x y
    have e : x+y ≤ 2*max x y := by omega
    exact (Nat.pow_le_pow_left e 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left 4 (by omega))

theorem lower (k n : ℕ) : n+1 ≤ (scale k n+1)^(2^k) := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [pow_succ, Nat.mul_comm, pow_mul]
    exact ih.trans (Nat.pow_le_pow_left (shrink_bounds _).1 _)

theorem upper (k : ℕ) : ∃ C : ℕ, ∀ n, (scale k n)^(2^k) ≤ C*n := by
  induction k with
  | zero => exact ⟨1, by simp [scale]⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨4^(2^k)*C, fun n => ?_⟩
    rw [pow_succ, Nat.mul_comm (2^k), pow_mul, mul_assoc]
    exact (Nat.pow_le_pow_left (shrink_bounds (scale k n)).2 (2^k)).trans
      (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (hC n))

theorem scale_le (k n : ℕ) : scale k n ≤ n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (Nat.unpair_add_le _).trans ih

theorem grows (k m n : ℕ) (h : m^(2^k) ≤ n) : m ≤ scale k n := by
  by_contra! he
  have := (lower k n).trans (Nat.pow_le_pow_left he (2^k))
  omega

theorem fits (t : ℕ → ℕ) (ht : ∃ c : ℕ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    1 / ((c : ℝ) * (n : ℝ) ^ c) ≤ (t n : ℝ) ∧ (t n : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ c) :
    ∃ k N : ℕ, ∀ n ≥ N, t (scale k n) ≤ n := by
  obtain ⟨c,hc,H⟩ := ht
  obtain ⟨C,hC⟩ := upper c
  refine ⟨c, (c*C+1)^(2^c), fun n hn => ?_⟩
  have hm := grows c _ _ hn
  have hpos : 1 ≤ scale c n := by omega
  have ht' : t (scale c n) ≤ c * scale c n ^ c := by
    exact_mod_cast (H _ hpos).2
  have hb : scale c n ^ c * (c*C+1) ≤ C*n := by
    calc
      _ ≤ scale c n ^ c * scale c n := Nat.mul_le_mul_left _ hm
      _ = scale c n ^ (c+1) := (pow_succ ..).symm
      _ ≤ scale c n ^ (2^c) := Nat.pow_le_pow_right hpos (Nat.lt_two_pow_self)
      _ ≤ _ := hC n
  apply ht'.trans
  by_contra! h
  have hm' := Nat.mul_le_mul_left C h.le
  nlinarith [Nat.pow_pos hpos (n := c)]

end HILL.PRG.Normalize
namespace HILL.PRG.Normalize
open WordCodecs UnpairMachine HybridTape

local notation "U" => fun n : ℕ => List.replicate n true

theorem shrink_pt : PolyTimeComputable (fun w => (U) (shrink w.length)) := by
  have h := polytime_append (polytime_comp decodeWord_polytime unaryParameter_polytime)
    (polytime_comp (polytime_comp decodeWord_polytime dropUnary_polytime) unaryParameter_polytime)
  simpa only [Function.comp_apply, decodeWord_eq, unaryParameter_encAdvice, dropUnary_encAdvice,
    unaryParameter_replicate, shrink, List.replicate_add] using h

theorem scale_pt (k : ℕ) : PolyTimeComputable (fun w => (U) (scale k w.length)) := by
  induction k with
  | zero => exact idPTimeParam.2
  | succ k ih =>
    simpa only [Function.comp_def, List.length_replicate, scale] using polytime_comp ih shrink_pt

theorem scale_pos (k n : ℕ) (hn : 1 ≤ n) : 1 ≤ scale k n :=
  grows k 1 n (by simpa using hn)

theorem length_pt (k : ℕ) (p : ℕ → ℕ) (hp : PTimeParam p) :
    PTimeParam (fun n => p (scale k n)) := by
  refine ⟨?_, by simpa only [Function.comp_def, List.length_replicate] using
    polytime_comp (scale_pt k) hp.2⟩
  obtain ⟨c,hc,h⟩ := hp.1
  refine ⟨c,hc,fun n hn => ?_⟩
  have hmn : (scale k n : ℝ) ≤ n := by exact_mod_cast scale_le k n
  have hp' := scale_pos k n hn
  have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmn c)
    (Nat.cast_nonneg (α := ℝ) c)
  exact ⟨(one_div_le_one_div_of_le (by positivity) hle).trans (h _ hp').1,
    (h _ hp').2.trans hle⟩

def clip (t : ℕ) (x : Bits) : Bits := (x ++ List.replicate t true).take t

theorem clip_mem (t : ℕ) (x : Bits) : clip t x ∈ cube t := by
  rw [mem_cube_length]
  simp [clip]

theorem clip_eq {t : ℕ} {x : Bits} (h : t ≤ x.length) : clip t x = x.take t :=
  List.take_append_of_le_length h

theorem clip_pt {f g : Bits → Bits} {t : Bits → ℕ}
    (ht : PolyTimeComputable (fun w => (U) (t w))) (hg : PolyTimeComputable g)
    (he : ∀ w, f w = clip (t w) (g w)) : PolyTimeComputable f := by
  have h := polytime_comp (polytime_append ht (polytime_append (polytime_constWord [false])
    (polytime_append hg ht))) takeUnary_polytime
  convert h using 1
  funext w
  rw [he]
  exact (takeUnary_replicate (t w) (g w ++ List.replicate (t w) true) (by simp)).symm

def padded (F : FunEns) (k : ℕ) : FunEns where
  t := id
  ℓ n := F.ℓ (scale k n)
  f _ n x := F.f 0 (scale k n) (clip (F.t (scale k n)) x)

theorem padded_pt (F : FunEns) (k : ℕ) (hF : F.PTime (fun _ => 0)) :
    (padded F k).PTime (fun _ => 0) := by
  obtain ⟨ht,hl,ha,M,hM,h⟩ := hF
  let s := fun w => scale k (unaryParameter w).length
  have hs : PolyTimeComputable (fun w => (U) (s w)) :=
    polytime_comp unaryParameter_polytime (scale_pt k)
  have ht' : PolyTimeComputable (fun w => (U) (F.t (s w))) :=
    polytime_comp unaryParameter_polytime (length_pt k F.t ht).2
  have hx := clip_pt ht' (splitAdviceHeader_polytime false) (fun _ => rfl)
  refine ⟨idPTimeParam, length_pt k F.ℓ hl, ha, _,
    polytime_comp (polytime_append hs (polytime_append (polytime_constWord [false,false]) hx)) hM, ?_⟩
  intro n x _
  have hs' : s (encAdvice n 0 x) = scale k n := by
    simp only [s, unaryParameter_encAdvice, List.length_replicate]
  simp only [Function.comp_apply, hs', splitAdviceHeader_encAdvice, Bool.false_eq_true, if_false]
  exact h _ _ (clip_mem _ _)


theorem poly_add {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p n + q n) :=
  isPoly_of_le (fun _ => Nat.add_le_pair _ _) (isPoly_pair hp hq)

theorem poly_mul {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p n * q n) := by
  apply isPoly_of_le _ (isPoly_pair hp hq)
  intro n
  have h := Nat.max_sq_add_min_le_pair (p n) (q n)
  exact (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans
    (by rw [← sq]; omega)

theorem poly_const (c : ℕ) : IsPoly (fun _ => c) :=
  ⟨c, fun _ => Nat.le_add_left _ _⟩

theorem poly_pow {p : ℕ → ℕ} (hp : IsPoly p) (d : ℕ) : IsPoly (fun n => p n ^ d) := by
  induction d with
  | zero => simpa using poly_const 1
  | succ d ih => simpa only [pow_succ] using poly_mul ih hp

theorem poly_comp {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p (q n)) := by
  obtain ⟨c,hc⟩ := hp
  exact isPoly_of_le (fun n => hc (q n))
    (poly_add (poly_mul (poly_const c) (poly_pow hq c)) (poly_const c))

/-- Pack the required instance length and tape prefix length into the total
    payload length. The unused random suffix never enters the simulated run. -/
def budget (F : FunEns) (A : Adv) (j : ℕ → ℕ) (m : ℕ) : ℕ :=
  Nat.pair (j m) (F.ℓ m + A.coins (j m)) - F.ℓ m

theorem budget_spec (F : FunEns) (A : Adv) (j : ℕ → ℕ) (m : ℕ) :
    A.coins (j m) ≤ budget F A j m ∧
    F.ℓ m + budget F A j m = Nat.pair (j m) (F.ℓ m + A.coins (j m)) := by
  unfold budget
  have := Nat.right_le_pair (j m) (F.ℓ m + A.coins (j m))
  omega

def arg (w : Bits) : Bits :=
  let d := decodeWord (dropUnary w)
  (unaryParameter d ++ [false]) ++ takeUnary (dropUnary d ++ dropUnary w)

theorem arg_pt : PolyTimeComputable arg := by
  have hd := polytime_comp dropUnary_polytime decodeWord_polytime
  have h := polytime_append
    (polytime_append (polytime_comp hd unaryParameter_polytime) (polytime_constWord [false]))
    (polytime_comp (polytime_append (polytime_comp hd dropUnary_polytime) dropUnary_polytime)
      takeUnary_polytime)
  unfold arg
  simpa only [Function.comp_def] using h

theorem arg_spec (F : FunEns) (A : Adv) (j : ℕ → ℕ) (m : ℕ) (y r : Bits)
    (hy : y.length = F.ℓ m) (hr : r.length = budget F A j m) :
    arg (enc m (y ++ r)) = enc (j m) (y ++ r.take (A.coins (j m))) := by
  obtain ⟨hc,he⟩ := budget_spec F A j m
  have hd := decodeWord_of_length_pair (y ++ r) (j m) (F.ℓ m + A.coins (j m))
    (by rw [List.length_append, hy, hr, he])
  simp only [arg, enc, dropUnary_replicate, hd, unaryParameter_encAdvice, dropUnary_encAdvice]
  rw [List.append_assoc _ [false] (y ++ r)]
  simp only [List.singleton_append]
  rw [takeUnary_replicate _ _ (by rw [List.length_append, hy, hr]; omega)]
  rw [← hy, List.take_length_add_append, List.append_assoc, List.singleton_append]

def simulate (F : FunEns) (A : Adv) (j : ℕ → ℕ) (ht : PTimeParam F.t)
    (hl : PTimeParam F.ℓ) (hj : IsPoly j) : Adv where
  run w := clip (F.t (unaryParameter w).length) (A.run (arg w))
  polyTime := clip_pt (t := fun w => F.t (unaryParameter w).length)
    (polytime_comp unaryParameter_polytime ht.2) (polytime_comp arg_pt A.polyTime) (fun _ => rfl)
  coins := budget F A j
  coinsPoly := isPoly_of_le (fun _ => Nat.sub_le _ _)
    (isPoly_pair hj (poly_add (ptimeParamIsPoly _ hl) (poly_comp A.coinsPoly hj)))

theorem avg_take (m n : ℕ) (h : m ≤ n) (f : Bits → ℝ) :
    (∑ x ∈ cube n, f (x.take m)) / (cube n).card =
    (∑ x ∈ cube m, f x) / (cube m).card := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← cube_append_image m d, Finset.sum_image (append_injOn m d),
    Finset.card_image_iff.mpr (append_injOn m d), Finset.product_eq_sprod, Finset.card_product, Finset.sum_product]
  have he : ∀ x ∈ cube m, ∀ y : Bits, (x ++ y).take m = x := by
    intro x hx y
    rw [← (mem_cube_length x m).mp hx, List.take_left]
  have hh : ∀ x ∈ cube m, (∑ y ∈ cube d, f ((x ++ y).take m)) = f x * (cube d).card := by
    intro x hx
    simp [he x hx, mul_comm]
  rw [Finset.sum_congr rfl hh, ← Finset.sum_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (cube_nonempty d).card_ne_zero)

def wins (F : FunEns) (A : Adv) (n : ℕ) (x r : Bits) : Prop :=
  let out := A.run (enc n (F.f 0 n x ++ r))
  out ∈ cube (F.t n) ∧ F.f 0 n out = F.f 0 n x

instance wins_dec (F : FunEns) (A : Adv) (n : ℕ) (x : Bits) : DecidablePred (wins F A n x) :=
  fun r => by unfold wins; infer_instance

theorem inv_avg (F : FunEns) (A : Adv) (n : ℕ) :
    invSucc F A n =
      (∑ x ∈ cube (F.t n), uniformProb (cube (A.coins n)) (wins F A n x)) /
      (cube (F.t n)).card :=
  uniformProb_product_average _ _ (wins F A n)

theorem reduction (F : FunEns) (A : Adv) (j : ℕ → ℕ) (hf : F.PTime (fun _ => 0))
    (hj : IsPoly j) (k m : ℕ) (he : scale k (j m) = m) (hfit : F.t m ≤ j m) :
    invSucc (padded F k) A (j m) ≤
      invSucc F (simulate F A j hf.1 hf.2.1 hj) m := by
  let B := simulate F A j hf.1 hf.2.1 hj
  let n := j m
  let G := padded F k
  rw [inv_avg, inv_avg, ← avg_take (F.t m) n hfit (fun x =>
    uniformProb (cube (B.coins m)) (wins F B m x))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro x hx
  change uniformProb (cube (A.coins n)) (wins G A n x) ≤
    uniformProb (cube (B.coins m)) (wins F B m (x.take (F.t m)))
  rw [← uniformProb_take_of_le _ (B.coins m) (budget_spec F A j m).1]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro r hr
  obtain ⟨hr,hwin⟩ := Finset.mem_filter.mp hr
  refine Finset.mem_filter.mpr ⟨hr, ?_⟩
  have hx' : F.t m ≤ x.length := hfit.trans (le_of_eq ((mem_cube_length x n).mp hx).symm)
  have hxt : x.take (F.t m) ∈ cube (F.t m) :=
    (mem_cube_length _ _).mpr (by simp [Nat.min_eq_left hx'])
  obtain ⟨M,hM,h⟩ := hf.2.2.2
  let y := F.f 0 m (x.take (F.t m))
  have hy : y.length = F.ℓ m := (h m _ hxt).2
  have harg := arg_spec F A j m y r hy ((mem_cube_length _ _).mp hr)
  have hxG : G.f 0 n x = y := by
    simp only [G, padded, n, he, clip_eq hx', y]
  change wins G A n x (r.take (A.coins n)) at hwin
  unfold wins at hwin
  rw [hxG] at hwin
  change clip (F.t (unaryParameter (enc m (y ++ r))).length)
      (A.run (arg (enc m (y ++ r)))) ∈ cube (F.t m) ∧
    F.f 0 m (clip (F.t (unaryParameter (enc m (y ++ r))).length)
      (A.run (arg (enc m (y ++ r))))) = y
  rw [harg, enc, unaryParameter_replicate, List.length_replicate]
  refine ⟨clip_mem _ _, ?_⟩
  simpa only [G, padded, n, he] using hwin.2


theorem secure (F : FunEns) (k N : ℕ) (hfit : ∀ n ≥ N, F.t (scale k n) ≤ n)
    (hf : IsOWF F) : IsOWF (padded F k) := by
  classical
  refine ⟨padded_pt F k hf.1, fun A d => ?_⟩
  let G := padded F k
  let Bad (m n : ℕ) : Prop :=
    scale k n = m ∧ N ≤ n ∧ 1 / (n : ℝ)^d ≤ invSucc G A n
  -- One representative per bad fiber suffices. Only the tape length uses this choice.
  have chooseBad (m : ℕ) : ∃ j : ℕ, j ≤ (m+1)^(2^k) ∧
      ((∃ n, Bad m n) → Bad m j) := by
    by_cases h : ∃ n, Bad m n
    · obtain ⟨n,hn⟩ := h
      refine ⟨n, ?_, fun _ => hn⟩
      rw [← hn.1]
      exact (Nat.le_succ n).trans (lower k n)
    · exact ⟨0,Nat.zero_le _,fun he => (h he).elim⟩
  choose j hbound hbad using chooseBad
  have hj : IsPoly j := isPoly_of_le hbound (poly_pow
    (poly_add (ptimeParamIsPoly _ idPTimeParam) (poly_const 1)) _)
  let B := simulate F A j hf.1.1 hf.1.2.1 hj
  obtain ⟨L,hL⟩ := hf.2 B (2 * 2^k * d)
  refine ⟨max N ((max L 2)^(2^k)),fun n hn => ?_⟩
  by_contra! h
  let m := scale k n
  have hm : max L 2 ≤ m := grows k _ _ (le_of_max_le_right hn)
  obtain ⟨he,hjN,hjbad⟩ := hbad m ⟨n,rfl,le_of_max_le_left hn,h⟩
  have hjfit := hfit (j m) hjN
  rw [he] at hjfit
  have hge : 2 ≤ m := (le_max_right _ _).trans hm
  have hjm : m ≤ j m := he.ge.trans (scale_le k (j m))
  have hjpow : j m ≤ m^(2 * 2^k) := by
    rw [pow_mul]
    exact (hbound m).trans (Nat.pow_le_pow_left (by nlinarith) _)
  have hdiv : 1 / (m : ℝ)^(2 * 2^k * d) ≤ 1 / (j m : ℝ)^d := by
    rw [pow_mul]
    have hjp : 0 < j m := by omega
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.pow_le_pow_left hjpow d
  exact (hL m ((le_max_left _ _).trans hm)).not_ge
    ((hdiv.trans hjbad).trans (reduction F A j hf.1 hj k m he hjfit))

end HILL.PRG.Normalize

open HILL.PRG HILL.PRG.Normalize

theorem solution :
    (∃ F : FunEns, IsOWF F) → ∃ F : FunEns, IsOWF F ∧ ∀ n, F.t n = n := by
  rintro ⟨F,hF⟩
  obtain ⟨k,N,hk⟩ := fits F.t hF.1.1.1
  exact ⟨padded F k, secure F k N hk hF, fun _ => rfl⟩
