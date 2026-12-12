-- Prove2me | solution 1 for HILL.PRG.prg_remove_advice
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:26:42.365103+00:00
-- url     : https://prove2.me/submissions/e7345cb1-6ce8-4bab-893a-ef942275c72b

import Theorems.hex_f5.hex_51.Thm_HILL_PRG_batch_calls_polytime
import Definitions.hex_b6.hex_13.Def_HILL_PRG_Constructions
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
TM2 word codecs, composition helpers, arithmetic and formatter adapted from
kmehltretter82, Prove2Me submission 60ed1103-ce11-4840-9993-39c0c8f7a32d
for HILL.PRG.false_entropy_to_pseudoentropy_with_gap (Apache-2.0).
The indexed mapper below modifies the affine-row formatter to emit successively
longer unary row indices together with the same arbitrary binary input.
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

open MachineContracts Turing.TM2Comp
private def tagBody (tag : UnaryFrameSym) : LoopBody Bool UnaryFrameSym :=
  ⟨fun _ => [tag], fun _ => 1, fun _ => by simp⟩

private def addBody : LoopBody UnaryFrameSym Bool :=
  ⟨fun _ => [true], fun _ => 1, fun _ => by decide⟩

private def mulBody : LoopBody (UnaryFrameSym × UnaryFrameSym) Bool where
  emit q := if q.1 = .tick ∧ q.2 = .separator then [true] else []
  cost _ := 1
  emit_length_le_cost q := by split <;> decide

private theorem addBody_runs (u v : ℕ) :
    ((List.replicate u .tick ++ List.replicate v .separator) :
      List UnaryFrameSym).flatMap addBody.emit = List.replicate (u+v) true := by
  simp [addBody, List.flatMap_append, List.flatMap_replicate]

private theorem mulBody_runs (u v : ℕ) :
    nestedLoopOutput mulBody (List.replicate u .tick ++ List.replicate v .separator) =
      List.replicate (u*v) true := by
  simp [nestedLoopOutput, mulBody, List.flatMap_append, List.flatMap_replicate]

private theorem tagBody_runs (tag : UnaryFrameSym) (w : Bits) :
    w.flatMap (tagBody tag).emit = List.replicate w.length tag := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (tag :: ·) ih

/-- Multiply two lengths computed from the same input, returning the result in unary. -/
theorem polytime_unary_product {f g : Bits → Bits}
    (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (fun w => List.replicate ((f w).length * (g w).length) true) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let left := Classical.choice (TM2ComputableInPolyTime.comp_scratch F
    (boundedLoop_computableInPolyTime (tagBody .tick)))
  let right := Classical.choice (TM2ComputableInPolyTime.comp_scratch G
    (boundedLoop_computableInPolyTime (tagBody .separator)))
  let both := unaryFrameSameInputConcat_computableInPolyTime left right
  have h := TM2ComputableInPolyTime.comp_scratch both (nestedLoop_computableInPolyTime mulBody)
  simpa only [Levin2003.PolyTimeComputable, Function.comp_def, tagBody_runs, mulBody_runs] using h

private def quoteBody : LoopBody Bool Bool where
  emit b := [true,b]
  cost _ := 2
  emit_length_le_cost _ := by simp

theorem quoteBits_polytime : PolyTimeComputable quoteBits :=
  ⟨boundedLoop_computableInPolyTime quoteBody⟩

theorem reverseWord_polytime : PolyTimeComputable (List.reverse : Bits → Bits) :=
  ⟨reverse_computableInPolyTime (Γ := Bool)⟩

end HILL.PRG
section HILL416_DropPrefix

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false

namespace HILL.PRG.DropPrefix

open Turing StateTransition WordCodecs

noncomputable section

inductive Tape
  | input | width | outRev | output
  deriving DecidableEq, Fintype

inductive Label
  | readWidth | skip | copy | reverseOutput
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))

private def push (t : Tape) (b : Bool) (next : Stmt) : Stmt := .push t (fun _ => b) next

private def pop (t : Tape) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  .pop t (fun _ b => b)
    (.branch Option.isSome (.branch (fun b => b.getD false) (bit true) (bit false)) empty)

private def program : Label → Stmt
  | .readWidth => pop .input (jump .skip) (fun b =>
    if b then push .width true (jump .readWidth) else jump .skip)
  | .skip => pop .width (jump .copy) (fun _ => pop .input (jump .skip) (fun _ => jump .skip))
  | .copy => pop .input (jump .reverseOutput) (fun b => push .outRev b (jump .copy))
  | .reverseOutput =>
    pop .outRev (.load (fun _ => none) .halt) (fun b => push .output b (jump .reverseOutput))

private def stk (input width rev out : Bits) : Tape → Bits
  | .input => input
  | .width => width
  | .outRev => rev
  | .output => out

private def cfg (l : Label) (input width rev out : Bits) : Cfg :=
  ⟨some l, none, stk input width rev out⟩

private def done (out : Bits) : Cfg := ⟨none, none, stk [] [] [] out⟩

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .readWidth
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev step := TM2.step program
private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n

private def one {x y : Cfg} (h : step x = some y) : Run x y 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def seq {a b c : Cfg} {m n : ℕ} (x : Run a b m) (y : Run b c n) : Run a c (m+n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def fields : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => ((fields xs).1 + 1, (fields xs).2)

private theorem fields_spec (n : ℕ) (w : Bits) :
    fields (List.replicate n true ++ false :: w) = (n, w) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, fields, ih]

private theorem fields_bound (w : Bits) : (fields w).1 + (fields w).2.length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simp [fields]
    | true => simp only [fields, List.length_cons]; omega

def run (w : Bits) : Bits := (fields w).2.drop (fields w).1

theorem run_replicate (n : ℕ) (w : Bits) :
    run (List.replicate n true ++ false :: w) = w.drop n := by
  simp only [run, fields_spec]

private theorem readTrue (xs a rev out : Bits) :
    step (cfg .readWidth (true :: xs) a rev out) = some (cfg .readWidth xs (true :: a) rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem readEnd (xs a rev out : Bits) :
    step (cfg .readWidth (false :: xs) a rev out) = some (cfg .skip xs a rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem readEmpty (a rev out : Bits) :
    step (cfg .readWidth [] a rev out) = some (cfg .skip [] a rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def readRun (w a rev out : Bits) :
    let p := fields w
    Run (cfg .readWidth w a rev out)
      (cfg .skip p.2 (List.replicate p.1 true ++ a) rev out) (p.1 + 1) := by
  induction w generalizing a with
  | nil => exact one (readEmpty a rev out)
  | cons b xs ih =>
    cases b with
    | false => exact one (readEnd xs a rev out)
    | true =>
      have hrepr (n : ℕ) : List.replicate n true ++ true :: a =
          List.replicate (n+1) true ++ a := by
        rw [List.replicate_add]
        simp [List.append_assoc]
      simpa only [fields, hrepr, Nat.add_comm 1 ((fields xs).1 + 1)] using
        seq (one (readTrue xs a rev out)) (ih (true :: a))

private theorem skipStep (w width rev out : Bits) :
    step (cfg .skip w (true :: width) rev out) = some (cfg .skip w.tail width rev out) := by
  cases w with
  | nil => (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))
  | cons b xs => cases b <;> (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem skipEnd (w rev out : Bits) :
    step (cfg .skip w [] rev out) = some (cfg .copy w [] rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def skipRun (w : Bits) (n : ℕ) (rev out : Bits) :
    Run (cfg .skip w (List.replicate n true) rev out)
      (cfg .copy (w.drop n) [] rev out) (n + 1) := by
  induction n generalizing w with
  | zero => exact one (skipEnd w rev out)
  | succ n ih =>
    have hd : w.drop (n + 1) = w.tail.drop n := by cases w <;> simp
    simpa only [hd, List.replicate_succ, Nat.add_comm 1 (n + 1)] using
      seq (one (skipStep w (List.replicate n true) rev out)) (ih w.tail)

private theorem copyStep (b : Bool) (xs rev out : Bits) :
    step (cfg .copy (b :: xs) [] rev out) = some (cfg .copy xs [] (b :: rev) out) := by
  cases b <;> (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem copyEnd (rev out : Bits) :
    step (cfg .copy [] [] rev out) = some (cfg .reverseOutput [] [] rev out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def copyRun (w rev out : Bits) :
    Run (cfg .copy w [] rev out)
      (cfg .reverseOutput [] [] (w.reverse ++ rev) out) (w.length + 1) := by
  induction w generalizing rev with
  | nil => exact one (copyEnd rev out)
  | cons b xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length + 1)] using seq (one (copyStep b xs rev out)) (ih (b :: rev))

private theorem emitStep (b : Bool) (w out : Bits) :
    step (cfg .reverseOutput [] [] (b :: w) out) = some (cfg .reverseOutput [] [] w (b :: out)) := by
  cases b <;> (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem emitEnd (out : Bits) :
    step (cfg .reverseOutput [] [] [] out) = some (done out) := by
  (simp [cfg, done, program, pop, push, jump, stk, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def emitRun (rev out : Bits) :
    Run (cfg .reverseOutput [] [] rev out) (done (rev.reverse ++ out)) (rev.length + 1) := by
  induction rev generalizing out with
  | nil => exact one (emitEnd out)
  | cons b xs ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (xs.length + 1)] using seq (one (emitStep b xs out)) (ih (b :: out))

private def runTime (w : Bits) :
    Run (cfg .readWidth w [] [] []) (done (run w)) (2 * w.length + 4) := by
  let p := fields w
  let tail := p.2.drop p.1
  have hread : Run (cfg .readWidth w [] [] []) (cfg .skip p.2 (List.replicate p.1 true) [] []) (p.1 + 1) := by
    simpa only [List.append_nil] using readRun w [] [] []
  have hcopy : Run (cfg .copy tail [] [] [])
      (cfg .reverseOutput [] [] tail.reverse []) (tail.length + 1) := by
    simpa only [List.append_nil] using copyRun tail [] []
  have hemit : Run (cfg .reverseOutput [] [] tail.reverse []) (done tail) (tail.length + 1) := by
    simpa only [List.append_nil, List.reverse_reverse, List.length_reverse] using emitRun tail.reverse []
  have hb : p.1 + p.2.length ≤ w.length := fields_bound w
  have ht : tail.length ≤ p.2.length := by simp [tail]
  exact relax (seq (seq (seq hread (skipRun p.2 p.1 [] [])) hcopy) hemit) (by omega)

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) : initList machine w = cfg .readWidth w [] [] [] := by
  refine cfg_eq (c := initList machine w) (d := cfg .readWidth w [] [] []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk]

theorem run_polytime : PolyTimeComputable run := by
  let time : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 4
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := time
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((run w).map id))
    (time.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq, time, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] using runTime w

end

end HILL.PRG.DropPrefix

end HILL416_DropPrefix

/-
Proposition 4.17, with a masked-chain stretch construction.
The TM2 subroutines, polynomial parameter bounds and averaging utilities
adapt code from kmehltretter82, Prove2Me submission
60ed1103-ce11-4840-9993-39c0c8f7a32d (Apache-2.0).
The bounded enumeration and realization library is shared with the
formalization of HILL.PRG.construction_6_8_ptime.
-/

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace HILL.PRG.EnumRowsMachine

open Turing StateTransition MachineContracts

noncomputable section

inductive Tape
  | input | count | seed | scratch | outRev | output
  deriving DecidableEq, Fintype

inductive Label
  | count | seedTag | seedBit | nextRow | row | restore | clearInput | clearSeed | emit
  deriving DecidableEq, Fintype

private abbrev Γ : Tape → Type := fun _ => Bool
private abbrev Stmt := TM2.Stmt Γ Label (Option Bool)
private abbrev Cfg := TM2.Cfg Γ Label (Option Bool)

private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))
private def push (t : Tape) (b : Bool) (next : Stmt) : Stmt := .push t (fun _ => b) next
private def pop (t : Tape) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  .pop t (fun _ b => b)
    (.branch Option.isSome (.branch (fun b => b.getD false) (bit true) (bit false)) empty)

private def emitBit (b : Bool) (next : Stmt) : Stmt :=
  push .outRev true (push .outRev b next)

private def program : Label → Stmt
  | .count => pop .input (jump .seedTag) (fun b =>
    if b then push .count true (jump .count) else jump .seedTag)
  | .seedTag => pop .input (jump .nextRow) (fun b =>
    if b then jump .seedBit else jump .nextRow)
  | .seedBit => pop .input (jump .nextRow) (fun b => push .seed b (jump .seedTag))

  | .nextRow => pop .count (jump .clearInput) (fun _ => jump .row)
  | .row => pop .seed (push .outRev false (jump .restore))
    (fun b => emitBit b (push .scratch b (jump .row)))
  | .restore => pop .scratch (push .seed true (jump .nextRow))
    (fun b => push .seed b (jump .restore))
  | .clearInput => pop .input (jump .clearSeed) (fun _ => jump .clearInput)
  | .clearSeed => pop .seed (jump .emit) (fun _ => jump .clearSeed)
  | .emit => pop .outRev (.load (fun _ => none) .halt) (fun b => push .output b (jump .emit))

private def stk (r c x s rev out : Bits) : Tape → Bits
  | .input => r
  | .count => c
  | .seed => x
  | .scratch => s
  | .outRev => rev
  | .output => out

private def cfg (l : Label) (r c x s rev out : Bits) : Cfg := ⟨some l, none, stk r c x s rev out⟩
private def done (out : Bits) : Cfg := ⟨none, none, stk [] [] [] [] [] out⟩

private def machine : FinTM2 where
  K := Tape
  k₀ := .input
  k₁ := .output
  Γ := Γ
  Λ := Label
  main := .count
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := program

private abbrev step := TM2.step program
private abbrev Run (x y : Cfg) (n : ℕ) := EvalsToInTime step x (some y) n
private def one {x y : Cfg} (h : step x = some y) : Run x y 1 := ⟨⟨1, h⟩, le_rfl⟩
private def seq {a b c : Cfg} {m n : ℕ} (x : Run a b m) (y : Run b c n) : Run a c (m+n) :=
  ⟨(EvalsToInTime.trans _ _ _ _ _ _ x y).toEvalsTo,
    (Nat.add_le_add y.steps_le_m x.steps_le_m).trans_eq (Nat.add_comm _ _)⟩

private def relax {a b : Cfg} {m n : ℕ} (h : Run a b m) (hle : m ≤ n) : Run a b n :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private def readCount : Bits → ℕ × Bits
  | [] => (0, [])
  | false :: xs => (0, xs)
  | true :: xs => ((readCount xs).1 + 1, (readCount xs).2)

private theorem readCount_size (w : Bits) : (readCount w).1 + (readCount w).2.length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simp [readCount]
    | true => simp only [readCount, List.length_cons]; omega

private theorem readCount_spec (j : ℕ) (w : Bits) :
    readCount (enc j w) = (j, w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ((readCount (enc j w)).1 + 1, (readCount (enc j w)).2) = (j+1, w)
    rw [ih]

private def readSeed : Bits → Bits × Bits
  | true :: b :: xs => ((readSeed xs).1 ++ [b], (readSeed xs).2)
  | false :: xs => ([], xs)
  | _ => ([], [])

private theorem readSeed_size (w : Bits) : 2 * (readSeed w).1.length + (readSeed w).2.length ≤ w.length := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> decide
  | cons_cons a b xs ih _ =>
    cases a with
    | false => simp [readSeed]
    | true => simp only [readSeed, List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega

private theorem readSeed_spec (x r : Bits) :
    readSeed (quoteBits x ++ false :: r) = (x.reverse, r) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change ((readSeed (quoteBits xs ++ false :: r)).1 ++ [b],
      (readSeed (quoteBits xs ++ false :: r)).2) = (List.reverse (b :: xs), r)
    rw [ih, List.reverse_cons]


private def rows (x : Bits) : ℕ → List Bits
  | 0 => []
  | j + 1 => x :: rows (true :: x) j

private def formatted (x : Bits) (j : ℕ) : Bits :=
  encodeWords (rows x j)

def format (w : Bits) : Bits :=
  let c := readCount w
  let q := readSeed c.2
  formatted q.1 c.1

private theorem countTrue (w c : Bits) :
    step (cfg .count (true :: w) c [] [] [] []) = some (cfg .count w (true :: c) [] [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem countFalse (w c : Bits) :
    step (cfg .count (false :: w) c [] [] [] []) = some (cfg .seedTag w c [] [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem countEnd (c : Bits) :
    step (cfg .count [] c [] [] [] []) = some (cfg .seedTag [] c [] [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def countRun (w c : Bits) :
    let p := readCount w
    Run (cfg .count w c [] [] [] [])
      (cfg .seedTag p.2 (List.replicate p.1 true ++ c) [] [] [] []) (p.1 + 1) := by
  induction w generalizing c with
  | nil => exact one (countEnd c)
  | cons b w ih =>
    cases b with
    | false => exact one (countFalse w c)
    | true =>
      have hr (n : ℕ) : List.replicate n true ++ true :: c =
          List.replicate (n+1) true ++ c := by rw [List.replicate_add]; simp [List.append_assoc]
      simpa only [readCount, hr, Nat.add_comm 1 ((readCount w).1 + 1)] using
        seq (one (countTrue w c)) (ih (true :: c))

private theorem seedTagTrue (w c x : Bits) :
    step (cfg .seedTag (true :: w) c x [] [] []) = some (cfg .seedBit w c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedTagFalse (w c x : Bits) :
    step (cfg .seedTag (false :: w) c x [] [] []) = some (cfg .nextRow w c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedTagEnd (c x : Bits) :
    step (cfg .seedTag [] c x [] [] []) = some (cfg .nextRow [] c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedValue (b : Bool) (w c x : Bits) :
    step (cfg .seedBit (b :: w) c x [] [] []) = some (cfg .seedTag w c (b :: x) [] [] []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem seedValueEnd (c x : Bits) :
    step (cfg .seedBit [] c x [] [] []) = some (cfg .nextRow [] c x [] [] []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def seedRun (w c x : Bits) :
    let p := readSeed w
    Run (cfg .seedTag w c x [] [] [])
      (cfg .nextRow p.2 c (p.1 ++ x) [] [] []) (2 * p.1.length + 2) := by
  induction w using List.twoStepInduction generalizing x with
  | nil => exact relax (one (seedTagEnd c x)) (by decide)
  | singleton b =>
    cases b with
    | false => exact relax (one (seedTagFalse [] c x)) (by decide)
    | true =>
      change Run (cfg .seedTag [true] c x [] [] []) (cfg .nextRow [] c x [] [] []) (1 + 1)
      exact seq (one (seedTagTrue [] c x)) (one (seedValueEnd c x))
  | cons_cons a b xs ih _ =>
    cases a with
    | false =>
      change Run (cfg .seedTag (false :: b :: xs) c x [] [] [])
        (cfg .nextRow (b :: xs) c x [] [] []) 2
      exact relax (one (seedTagFalse (b :: xs) c x)) (by decide)
    | true =>
      have h := seq (seq (one (seedTagTrue (b :: xs) c x)) (one (seedValue b xs c x))) (ih (b :: x))
      have ht : 2 * ((readSeed xs).1 ++ [b]).length + 2 = 1+1+(2*(readSeed xs).1.length+2) := by
        simp only [List.length_append, List.length_singleton]; omega
      simpa only [readSeed, ht, List.append_assoc, List.singleton_append] using h


private theorem startRow (r c x rev : Bits) :
    step (cfg .nextRow r (true :: c) x [] rev []) =
      some (cfg .row r c x [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem endRows (r x rev : Bits) :
    step (cfg .nextRow r [] x [] rev []) = some (cfg .clearInput r [] x [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))


private theorem pairStep (b : Bool) (r c x s rev : Bits) :
    step (cfg .row r c (b :: x) s rev []) =
      some (cfg .row r c x (b :: s) (b :: true :: rev) []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem endPairs (r c s rev : Bits) :
    step (cfg .row r c [] s rev []) = some (cfg .restore r c [] s (false :: rev) []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))


private def pairRun (r c x s rev : Bits) :
    Run (cfg .row r c x s rev [])
      (cfg .restore r c [] (x.reverse ++ s)
        (false :: ((quoteBits x).reverse ++ rev)) []) (x.length+1) := by
  induction x generalizing s rev with
  | nil => exact one (endPairs r c s rev)
  | cons b x ih =>
    simpa only [quoteBits, List.flatMap_cons, List.cons_append, List.nil_append,
      List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (x.length + 1)] using
      seq (one (pairStep b r c x s rev)) (ih (b :: s) (b :: true :: rev))

private theorem restoreStep (b : Bool) (r c x s rev : Bits) :
    step (cfg .restore r c x (b :: s) rev []) =
      some (cfg .restore r c (b :: x) s rev []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem restoreEnd (r c x rev : Bits) :
    step (cfg .restore r c x [] rev []) = some (cfg .nextRow r c (true :: x) [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def restoreRun (r c x s rev : Bits) :
    Run (cfg .restore r c x s rev [])
      (cfg .nextRow r c (true :: (s.reverse ++ x)) [] rev []) (s.length+1) := by
  induction s generalizing x with
  | nil => exact one (restoreEnd r c x rev)
  | cons b s ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (s.length + 1)] using seq (one (restoreStep b r c x s rev)) (ih (b :: x))


private def rowsRun (r x rev : Bits) (j : ℕ) :
    Run (cfg .nextRow r (List.replicate j true) x [] rev [])
      (cfg .clearInput r [] (List.replicate j true ++ x) [] ((formatted x j).reverse ++ rev) [])
      (j * (2*x.length + 2 + j) + 1) := by
  induction j generalizing x rev with
  | zero =>
    simpa only [Nat.zero_mul, Nat.zero_add, formatted, rows, encodeWords,
      List.flatMap_nil, List.reverse_nil, List.nil_append, List.replicate_zero] using one (endRows r x rev)
  | succ j ih =>
    let c := List.replicate j true
    let suf := false :: ((quoteBits x).reverse ++ rev)
    have hRestore :
        Run (cfg .restore r c [] x.reverse suf [])
          (cfg .nextRow r c (true :: x) [] suf []) (x.length+1) := by
      simpa only [List.length_reverse, List.reverse_reverse, List.append_nil] using
        restoreRun r c [] x.reverse suf
    have hp :
        Run (cfg .row r c x [] rev [])
          (cfg .restore r c [] x.reverse suf []) (x.length+1) := by
      simpa only [List.append_nil, suf] using pairRun r c x [] rev
    have h := seq (seq (seq (one (startRow r c x rev)) hp) hRestore) (ih (true :: x) suf)
    have hTime : 1 + (x.length+1) + (x.length+1) + (j*(2*(x.length+1)+2+j)+1) =
        (j+1)*(2*x.length+2+(j+1))+1 := by ring
    have happ : List.replicate j true ++ true :: x = true :: (List.replicate j true ++ x) := by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ', List.replicate_succ, List.cons_append]
    simpa only [c, suf, List.length_cons, List.replicate_succ, hTime, happ,
      formatted, rows, encodeWords, List.flatMap_cons, List.reverse_append, quoteBits,
      List.cons_append, List.nil_append, List.reverse_cons, List.reverse_singleton,
      List.append_assoc, List.singleton_append] using h

private theorem clearInputStep (b : Bool) (r x rev : Bits) :
    step (cfg .clearInput (b :: r) [] x [] rev []) =
      some (cfg .clearInput r [] x [] rev []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem clearInputEnd (x rev : Bits) :
    step (cfg .clearInput [] [] x [] rev []) = some (cfg .clearSeed [] [] x [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def clearInputRun (r x rev : Bits) :
    Run (cfg .clearInput r [] x [] rev []) (cfg .clearSeed [] [] x [] rev []) (r.length+1) := by
  induction r with
  | nil => exact one (clearInputEnd x rev)
  | cons b r ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (r.length + 1)] using
      seq (one (clearInputStep b r x rev)) ih

private theorem clearSeedStep (b : Bool) (x rev : Bits) :
    step (cfg .clearSeed [] [] (b :: x) [] rev []) = some (cfg .clearSeed [] [] x [] rev []) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem clearSeedEnd (rev : Bits) :
    step (cfg .clearSeed [] [] [] [] rev []) = some (cfg .emit [] [] [] [] rev []) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def clearSeedRun (x rev : Bits) :
    Run (cfg .clearSeed [] [] x [] rev []) (cfg .emit [] [] [] [] rev []) (x.length+1) := by
  induction x with
  | nil => exact one (clearSeedEnd rev)
  | cons b x ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (x.length + 1)] using
      seq (one (clearSeedStep b x rev)) ih

private theorem emitStep (b : Bool) (rev out : Bits) :
    step (cfg .emit [] [] [] [] (b :: rev) out) = some (cfg .emit [] [] [] [] rev (b :: out)) := by
  cases b <;> (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private theorem emitEnd (out : Bits) :
    step (cfg .emit [] [] [] [] [] out) = some (done out) := by
  (simp [cfg, done, stk, program, pop, push, jump, emitBit, Function.update] <;>
    (funext k; cases k <;> simp [stk, Function.update]))

private def emitRun (rev out : Bits) :
    Run (cfg .emit [] [] [] [] rev out) (done (rev.reverse ++ out)) (rev.length+1) := by
  induction rev generalizing out with
  | nil => exact one (emitEnd out)
  | cons b rev ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (rev.length + 1)] using seq (one (emitStep b rev out)) (ih (b :: out))

private theorem quoteBits_length (x : Bits) : (quoteBits x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change (true :: b :: quoteBits xs).length = _
    simp only [List.length_cons, ih]
    omega


private theorem formatted_length (x : Bits) (j : ℕ) :
    (formatted x j).length = j * (2*x.length+j) := by
  induction j generalizing x with
  | zero => simp [formatted, rows, encodeWords]
  | succ j ih =>
    change ((quoteBits x ++ [false]) ++ formatted (true :: x) j).length = _
    simp only [List.length_append, List.length_singleton, quoteBits_length, ih, List.length_cons, List.length_nil]
    ring

private def formatRun (w : Bits) :
    Run (cfg .count w [] [] [] [] []) (done (format w))
      ((w.length+1)*(10*w.length+10)) := by
  let p := readCount w
  let q := readSeed p.2
  let x := q.1
  let r := q.2
  let rest := List.replicate p.1 true ++ x
  let rev := (formatted x p.1).reverse
  have h1 : Run (cfg .count w [] [] [] [] [])
      (cfg .seedTag p.2 (List.replicate p.1 true) [] [] [] []) (p.1+1) := by
    simpa only [List.append_nil] using countRun w []
  have h2 : Run (cfg .seedTag p.2 (List.replicate p.1 true) [] [] [] [])
      (cfg .nextRow r (List.replicate p.1 true) x [] [] []) (2*x.length+2) := by
    simpa only [List.append_nil] using seedRun p.2 (List.replicate p.1 true) []

  have h3 : Run (cfg .nextRow r (List.replicate p.1 true) x [] [] [])
      (cfg .clearInput r [] rest [] rev []) (p.1*(2*x.length+2+p.1)+1) := by
    simpa only [List.append_nil] using rowsRun r x [] p.1
  have h6 : Run (cfg .emit [] [] [] [] rev []) (done (format w))
      (p.1*(2*x.length+p.1)+1) := by
    simpa only [rev, format, p, q, x, r, List.reverse_reverse, List.append_nil,
      List.length_reverse, formatted_length] using emitRun rev []
  have hp : p.1 + p.2.length ≤ w.length := readCount_size w
  have hq : 2*x.length + r.length ≤ p.2.length := readSeed_size p.2
  have hRest : rest.length = p.1 + x.length := by simp [rest]
  have hRowCost : p.1*(2*x.length+2+p.1) ≤ w.length*(3*w.length+2) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact relax (seq (seq (seq (seq (seq h1 h2) h3) (clearInputRun r rest rev))
    (clearSeedRun rest rev)) h6) (by nlinarith)

private theorem cfg_eq {c d : Cfg} (hl : c.l = d.l) (hv : c.var = d.var)
    (hs : ∀ t, c.stk t = d.stk t) : c = d := by
  have he := funext hs
  cases c
  cases d
  cases hl
  cases hv
  cases he
  rfl

private theorem init_eq (w : Bits) : initList machine w = cfg .count w [] [] [] [] [] := by
  refine cfg_eq (c := initList machine w) (d := cfg .count w [] [] [] [] []) rfl rfl ?_
  intro t
  cases t <;> simp [machine, initList, cfg, stk]

private theorem halt_eq (w : Bits) : haltList machine w = done w := by
  refine cfg_eq (c := haltList machine w) (d := done w) rfl rfl ?_
  intro t
  cases t <;> simp [machine, haltList, done, stk]

/-- Frame all indexed inputs while copying the shared seed once per row. -/
theorem format_polytime : PolyTimeComputable format := by
  let p : Polynomial ℕ :=
    (Polynomial.X + 1) * (Polynomial.C 10 * Polynomial.X + Polynomial.C 10)
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := p
    outputsFun := ?_ }⟩
  intro w
  change Run (initList machine (w.map id)) (haltList machine ((format w).map id))
    (p.eval w.length)
  simpa only [List.map_id, init_eq, halt_eq, p, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C] using formatRun w


private theorem rows_eq (w : Bits) (k j : ℕ) :
    rows (enc j w) k = (List.range k).map (fun i => enc (j+i) w) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [rows, show true :: enc j w = enc (j+1) w by rfl, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Function.comp_def, Nat.add_zero]
    congr 2
    funext i
    rw [show j + 1 + i = j + i.succ by omega]

theorem format_spec (j : ℕ) (w : Bits) :
    format (enc j (quoteBits (enc 0 w).reverse ++ [false])) =
      encodeWords ((List.finRange j).map (fun i => enc i.val w)) := by
  simp only [format, readCount_spec, readSeed_spec _ [], List.reverse_reverse, formatted,
    rows_eq, Nat.zero_add]
  rw [show (fun i : Fin j => enc i.val w) = (fun i => enc i w) ∘ Fin.val from rfl,
    ← List.map_map, show (List.finRange j).map Fin.val = List.range j by
      apply List.ext_getElem <;> simp]

end
end HILL.PRG.EnumRowsMachine

namespace HILL.PRG.Realizes

open MachineContracts WordCodecs CLRS.Chapter34.Turing.PolyBuilder

variable {α β : Type} {i x y : α → Bits} {m n k : α → ℕ}

/-- A uniform TM2 certificate over a structured, possibly dependent input domain. -/
def R (i x : α → Bits) : Prop :=
  ∃ M : Bits → Bits, PolyTimeComputable M ∧ ∀ a, M (i a) = x a

def N (i : α → Bits) (n : α → ℕ) : Prop :=
  R i (fun a => List.replicate (n a) true)

theorem R.congr (h : R i x) (e : ∀ a, x a = y a) : R i y :=
  (funext e : x = y) ▸ h

theorem N.congr (h : N i m) (e : ∀ a, m a = n a) : N i n :=
  (funext e : m = n) ▸ h

theorem R.input (i : α → Bits) : R i i :=
  ⟨id,polytime_idWord,fun _ => rfl⟩

theorem R.const (i : α → Bits) (v : Bits) : R i (fun _ => v) :=
  ⟨_,polytime_constWord v,fun _ => rfl⟩

theorem N.const (i : α → Bits) (c : ℕ) : N i (fun _ => c) :=
  R.const i (List.replicate c true)

theorem R.run (h : R i x) {M : Bits → Bits} (hM : PolyTimeComputable M) :
    R i (fun a => M (x a)) := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨_,polytime_comp hA hM,fun a => congrArg M (he a)⟩

theorem R.append (hx : R i x) (hy : R i y) : R i (fun a => x a ++ y a) := by
  obtain ⟨A,hA,he⟩ := hx
  obtain ⟨B,hB,hf⟩ := hy
  exact ⟨_,polytime_append hA hB,fun a => congrArg₂ (· ++ ·) (he a) (hf a)⟩

theorem R.bind {p q : β → Bits} (h : R p q) (f : α → β) (hp : R i (fun a => p (f a))) :
    R i (fun a => q (f a)) := by
  obtain ⟨A,hA,he⟩ := h
  exact (hp.run hA).congr fun a => he _

theorem R.len (h : R i x) : N i (fun a => (x a).length) := by
  obtain ⟨A,hA,he⟩ := h
  refine ⟨_,polytime_unary_product hA (polytime_constWord [true]),fun a => ?_⟩
  simp [he]

theorem N.word (h : N i n) : R i (fun a => List.replicate (n a) true) := h

theorem N.add (hm : N i m) (hn : N i n) : N i (fun a => m a + n a) :=
  (hm.word.append hn.word).congr (fun _ => (List.replicate_add ..).symm)

theorem N.mul (hm : N i m) (hn : N i n) : N i (fun a => m a * n a) := by
  obtain ⟨A,hA,he⟩ := hm
  obtain ⟨B,hB,hf⟩ := hn
  refine ⟨_,polytime_unary_product hA hB,fun a => ?_⟩
  simp only [he,hf,List.length_replicate]

theorem N.enc (hn : N i n) (hx : R i x) : R i (fun a => HILL.PRG.enc (n a) (x a)) :=
  hn.word.append ((R.const i [false]).append hx)

theorem N.encA (hn : N i n) (hm : N i m) (hx : R i x) :
    R i (fun a => encAdvice (n a) (m a) (x a)) :=
  hn.enc (hm.enc hx)

theorem R.first (h : R i (fun a => enc (n a) (x a))) : N i n :=
  (h.run unaryParameter_polytime).congr (fun _ => unaryParameter_replicate _ _)

theorem R.rest (h : R i (fun a => enc (n a) (x a))) : R i x :=
  (h.run dropUnary_polytime).congr (fun _ => dropUnary_replicate _ _)

theorem R.drop (hx : R i x) (hn : N i n) : R i (fun a => (x a).drop (n a)) :=
  ((hn.enc hx).run DropPrefix.run_polytime).congr (fun _ => DropPrefix.run_replicate _ _)

theorem R.take (hx : R i x) (hn : N i n) (hle : ∀ a, n a ≤ (x a).length) :
    R i (fun a => (x a).take (n a)) :=
  ((hn.enc hx).run takeUnary_polytime).congr (fun a => takeUnary_replicate _ _ (hle a))

theorem N.sub (hm : N i m) (hn : N i n) : N i (fun a => m a - n a) :=
  (hm.word.drop hn).len.congr (by simp)

theorem R.bit (hx : R i x) (hn : N i n) (hlt : ∀ a, n a < (x a).length) :
    R i (fun a => [(x a)[n a]'(hlt a)]) := by
  refine ((hx.drop hn).take (N.const i 1) (fun a => ?_)).congr (fun a => ?_)
  · simp only [List.length_drop]; have := hlt a; omega
  · rw [List.drop_eq_getElem_cons (hlt a)]; rfl

abbrev Row (k : α → ℕ) := Σ a, Fin (k a)
def rowIn (i : α → Bits) (k : α → ℕ) (p : Row k) := enc p.2.val (i p.1)

theorem R.lift (h : R i x) (k : α → ℕ) :
    R (rowIn i k) (fun p => x p.1) :=
  h.bind Sigma.fst ((R.input (rowIn i k)).run dropUnary_polytime |>.congr fun p =>
    dropUnary_replicate p.2.val (i p.1))

theorem N.lift (h : N i n) (k : α → ℕ) :
    N (rowIn i k) (fun p => n p.1) := h.word.lift k

theorem N.index (i : α → Bits) (k : α → ℕ) :
    N (rowIn i k) (fun p => p.2.val) :=
  ((R.input (rowIn i k)).run unaryParameter_polytime).congr (fun p =>
    unaryParameter_replicate p.2.val (i p.1))

theorem R.flat {f : (a : α) → Fin (k a) → Bits} (hk : N i k)
    (hf : R (rowIn i k) (fun a => f a.1 a.2)) :
    R i (fun a => (List.finRange (k a)).flatMap (f a)) := by
  obtain ⟨M,hM,he⟩ := hf
  have hb : BatchCallsContract := batch_calls_polytime
  obtain ⟨B,hB,hbe⟩ := plainBatchCalls_of_batchCalls hb
    (M ∘ splitAdviceHeader false) (polytime_comp (splitAdviceHeader_polytime false) hM)
  have hx := (((N.const i 0).enc (R.input i)).run reverseWord_polytime).run quoteBits_polytime
  have hr := (hk.enc (hx.append (R.const i [false]))).run EnumRowsMachine.format_polytime
  refine (((N.const i 0).encA (N.const i 0) hr).run hB).congr (fun a => ?_)
  rw [EnumRowsMachine.format_spec, hbe, List.map_map]
  simp only [Function.comp_def, splitAdviceHeader_encAdvice, Bool.false_eq_true, if_false]
  have hh : (fun j : Fin (k a) => M (enc j.val (i a))) = f a :=
    funext fun j => he ⟨a,j⟩
  rw [hh, List.flatMap_def]

end HILL.PRG.Realizes
namespace HILL.PRG.Realizes

open MachineContracts WordCodecs CLRS.Chapter34.Turing.PolyBuilder
open scoped Classical

variable {α : Type} {i x y : α → Bits} {m n k : α → ℕ} {P Q : α → Prop}

def Test (i : α → Bits) (P : α → Prop) : Prop :=
  N i (fun a => if P a then 1 else 0)

theorem N.sum {f : (a : α) → Fin (k a) → ℕ} (hk : N i k)
    (hf : N (rowIn i k) (fun a => f a.1 a.2)) :
    N i (fun a => ∑ j, f a j) := by
  refine (R.flat (f := fun a j => List.replicate (f a j) true) hk hf.word).len.congr ?_
  intro a
  rw [List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  simp only [List.length_replicate]

theorem Test.num (h : Test i P) :
    N i (fun a => if P a then 1 else 0) := h

theorem Test.congr (h : Test i P) (e : ∀ a, P a ↔ Q a) : Test i Q :=
  (funext fun a => propext (e a) : P = Q) ▸ h

theorem Test.not (hp : Test i P) : Test i (fun a => ¬P a) :=
  ((N.const i 1).sub hp.num).congr (by intro a; by_cases h : P a <;> simp [h])

theorem Test.and (hp : Test i P) (hq : Test i Q) : Test i (fun a => P a ∧ Q a) :=
  (hp.num.mul hq.num).congr (by intro a; by_cases h : P a <;> simp [h])

theorem Test.ex {p : (a : α) → Fin (k a) → Prop} (hk : N i k)
    (hp : Test (rowIn i k) (fun a => p a.1 a.2)) : Test i (fun a => ∃ j, p a j) := by
  have h := N.sum (f := fun a j => if p a j then 1 else 0) hk hp.num
  have h0 : Test i (fun a => ¬ ∃ j, p a j) := by
    refine ((N.const i 1).sub h).congr ?_
    intro a
    by_cases h : ∃ j, p a j
    · rw [if_neg (not_not.mpr h)]
      obtain ⟨j,hj⟩ := h
      exact Nat.sub_eq_zero_of_le ((show 1 ≤ if p a j then 1 else 0 by simp [hj]).trans
        (Finset.single_le_sum (f := fun j => if p a j then 1 else 0) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ j)))
    · simp [show ∀ j, ¬ p a j from not_exists.mp h]
  exact h0.not.congr (fun a => not_not)

theorem N.eq_zero (hm : N i m) : Test i (fun a => m a = 0) :=
  ((N.const i 1).sub hm).congr (by intro a; split <;> omega)

theorem N.le (hm : N i m) (hn : N i n) : Test i (fun a => m a ≤ n a) :=
  (hm.sub hn).eq_zero.congr (fun _ => Nat.sub_eq_zero_iff_le)

theorem N.eq (hm : N i m) (hn : N i n) : Test i (fun a => m a = n a) :=
  ((hm.le hn).and (hn.le hm)).congr (fun _ => le_antisymm_iff.symm)

theorem N.dvd (hm : N i m) (hn : N i n) : Test i (fun a => m a ∣ n a) := by
  let l := fun a => n a + 1
  have hl : N i l := hn.add (N.const i 1)
  have he := Test.ex (p := fun a j => n a = m a * j.val) hl
    ((hn.lift l).eq ((hm.lift l).mul (N.index i l)))
  refine he.congr ?_
  intro a
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨j.val,hj⟩
  · rintro ⟨j,hj⟩
    by_cases h : n a = 0
    · exact ⟨⟨0,Nat.succ_pos _⟩,by simp [h]⟩
    · have h' : m a ≠ 0 := fun e => h (by simp [hj,e])
      have hj' : j ≤ n a := hj ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h')
      exact ⟨⟨j,Nat.lt_succ_of_le hj'⟩,hj⟩

theorem N.powTwo (hn : N i n) : Test i (fun a => ∃ j : ℕ, n a = 2^j) := by
  let l := fun a => n a + 1
  have hl : N i l := hn.add (N.const i 1)
  have d := N.index i l
  have he := Test.ex (p := fun a j => (2 ≤ j.val ∧ j.val ∣ n a) ∧ ¬ 2 ∣ j.val) hl
    ((((N.const _ 2).le d).and (d.dvd (hn.lift l))).and ((N.const _ 2).dvd d).not)
  refine (hn.eq_zero.not.and he.not).congr ?_
  intro a
  constructor
  · rintro ⟨ha,hno⟩
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd ha ?_⟩
    intro q hq hd
    apply (hq.dvd_iff_eq (by decide : 2 ≠ 1)).mp
    exact of_not_not fun h => hno ⟨⟨q,Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hd)⟩,⟨hq.two_le,hd⟩,h⟩
  · rintro ⟨j,hj⟩
    refine ⟨by rw [hj]; positivity, ?_⟩
    rintro ⟨d,⟨hd,hd'⟩,hd2⟩
    rw [hj] at hd'
    obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd'
    cases b with
    | zero => simp [hb] at hd
    | succ b => exact hd2 (by rw [hb,pow_succ]; exact dvd_mul_left _ _)

theorem countPowers (n : ℕ) :
    (∑ j : Fin n, if ∃ a : ℕ, j.val = 2^a then 1 else 0) = Nat.clog 2 n := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  symm
  rw [← Finset.card_range (Nat.clog 2 n)]
  refine Finset.card_bij (fun j hj => ⟨2^j,
    Nat.pow_lt_of_lt_clog (Finset.mem_range.mp hj)⟩) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,rfl⟩
  · intro j hj k hk he
    exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective (congrArg Fin.val he)
  · intro d hd
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hd).2
    have he : 2^j < n := hj ▸ d.isLt
    exact ⟨j, Finset.mem_range.mpr ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr he),
      Fin.ext hj.symm⟩

theorem N.clog (hn : N i n) : N i (fun a => Nat.clog 2 (n a)) :=
  (N.sum (f := fun a j => if ∃ b : ℕ, j.val = 2^b then 1 else 0) hn
    (N.index i n).powTwo.num).congr (fun _ => countPowers _)

theorem R.mask (hp : Test i P) (hx : R i x) : R i (fun a => if P a then x a else []) := by
  refine (hx.take (hp.num.mul hx.len) (fun a => ?_)).congr (fun a => ?_)
  · by_cases h : P a <;> simp [h]
  · by_cases h : P a <;> simp [h]

theorem R.ite (hp : Test i P) (hx : R i x) (hy : R i y) :
    R i (fun a => if P a then x a else y a) :=
  ((R.mask hp hx).append (R.mask hp.not hy)).congr (by intro a; by_cases h : P a <;> simp [h])

theorem R.and {f g : α → Bool} (hf : R i (fun a => [f a])) (hg : R i (fun a => [g a])) :
    R i (fun a => [f a && g a]) := by
  have hp := (hf.append (R.const i [false])).run unaryParameter_polytime
  have ht : Test i (fun a => f a = true) :=
    hp.len.congr (fun a => by cases e : f a <;> simp only [e, Bool.false_eq_true, if_true, if_false] <;> rfl)
  exact (R.ite ht hg (R.const i [false])).congr (by intro a; cases e : f a <;> simp [e])

end HILL.PRG.Realizes

namespace HILL.PRG

theorem mem_cube_iff_length {x : Bits} {T : ℕ} : x ∈ cube T ↔ x.length = T := by
  unfold cube Levin2003.cube
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    simp
  · intro h
    subst T
    exact ⟨fun i => x[i.val], List.ofFn_getElem⟩

namespace Blocks

def flatten {k : ℕ} (xs : Fin k → Bits) : Bits := (List.ofFn xs).flatten

def block {k : ℕ} (T : ℕ) (x : Bits) (i : Fin k) : Bits :=
  (x.drop (i.val * T)).take T

theorem flatten_length {k T : ℕ} (xs : Fin k → Bits)
    (hx : ∀ i, (xs i).length = T) : (flatten xs).length = k * T := by
  induction k with
  | zero => simp [flatten]
  | succ k ih =>
    simp only [flatten, List.ofFn_succ, List.flatten_cons, List.length_append, hx]
    rw [← flatten, ih _ (fun i => hx i.succ), Nat.succ_mul, Nat.add_comm]

theorem block_length {k T : ℕ} {x : Bits} (h : x.length = k * T) (i : Fin k) :
    (block T x i).length = T := by
  have hbound : (i.val + 1) * T ≤ k * T := Nat.mul_le_mul_right T i.isLt
  rw [Nat.add_mul, one_mul] at hbound
  simpa [block, h] using (Nat.min_eq_left (show T ≤ k * T - i.val * T by omega))

theorem block_flatten {k T : ℕ} (xs : Fin k → Bits)
    (hx : ∀ i, (xs i).length = T) (i : Fin k) : block T (flatten xs) i = xs i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [block, flatten, List.ofFn_succ] using
        List.take_left' (l₂ := flatten (fun i : Fin k => xs i.succ)) (hx 0)
    · have hdrop : (flatten xs).drop T = flatten (fun i : Fin k => xs i.succ) := by
        simpa [flatten, List.ofFn_succ] using
          List.drop_left' (l₂ := flatten (fun i : Fin k => xs i.succ)) (hx 0)
      change ((flatten xs).drop ((j.val + 1) * T)).take T = xs j.succ
      rw [Nat.add_mul, one_mul, Nat.add_comm (j.val * T) T, ← List.drop_drop, hdrop]
      exact ih _ (fun i => hx i.succ) j

end Blocks
namespace Realizes

open MachineContracts WordCodecs CLRS.Chapter34.Turing.PolyBuilder
open scoped Classical

variable {α : Type} {i x y : α → Bits} {m n k : α → ℕ} {P : α → Prop}

theorem R.cases (hp : Test i P)
    (ht : R (fun a : {a // P a} => i a) (fun a => x a))
    (hf : R (fun a : {a // ¬ P a} => i a) (fun a => x a)) : R i x := by
  obtain ⟨A,hA,eA⟩ := ht
  obtain ⟨B,hB,eB⟩ := hf
  refine (R.ite hp ((R.input i).run hA) ((R.input i).run hB)).congr ?_
  intro a
  split
  · next h => exact eA ⟨a,h⟩
  · next h => exact eB ⟨a,h⟩

theorem R.wordTest (hx : R i x) (v : Bits) : Test i (fun a => x a = v) := by
  induction v generalizing x with
  | nil => exact hx.len.eq_zero.congr (fun _ => List.length_eq_zero_iff)
  | cons b v ih =>
    have hp := (hx.run unaryParameter_polytime).len.eq_zero
    have htail := ih (hx.drop (N.const i 1))
    have hhead (w : Bits) :
        (unaryParameter w).length = 0 ↔ w.head? ≠ some true := by
      cases w with
      | nil => simp [unaryParameter,rewriteStatefulFlatMap,rewriteStatefulFlatMapFrom]; rfl
      | cons c w =>
        cases c with
        | false =>
          rw [show unaryParameter (false :: w) = [] from unaryParameter_replicate 0 w]
          simp
        | true =>
          change (true :: _).length = 0 ↔ _
          simp
    cases b with
    | false =>
      refine ((hx.len.eq_zero.not.and hp).and htail).congr ?_
      intro a
      rw [hhead]
      cases x a with
      | nil => simp
      | cons b xs => cases b <;> simp
    | true =>
      refine (hp.not.and htail).congr ?_
      intro a
      rw [hhead]
      cases x a with
      | nil => simp
      | cons b xs => cases b <;> simp

theorem R.table (s : Finset Bits) (f : Bits → Bits) :
    ∃ M : Bits → Bits, PolyTimeComputable M ∧ ∀ w ∈ s, M w = f w := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨id,polytime_idWord,fun w hw => False.elim (Finset.notMem_empty _ hw)⟩
  | @insert v s hv ih =>
    obtain ⟨M,hM,he⟩ := ih
    obtain ⟨A,hA,h⟩ := R.ite ((R.input (id : Bits → Bits)).wordTest v)
      (R.const _ (f v)) ((R.input _).run hM)
    refine ⟨A,hA,fun w hw => ?_⟩
    change A (id w) = f w
    rw [h]
    simp only [id_eq]
    split
    · next h => rw [h]
    · next h => exact he w ((Finset.mem_insert.mp hw).resolve_left h)

theorem R.finite (x : α → Bits) (d : ℕ) (hd : ∀ a, (i a).length = d)
    (hinj : Function.Injective i) : R i x := by
  classical
  let table := fun w => if h : ∃ a, i a = w then x h.choose else []
  obtain ⟨M,hM,he⟩ := R.table (cube d) table
  refine ⟨M,hM,fun a => ?_⟩
  rw [he _ (mem_cube_iff_length.mpr (hd a))]
  have ha : ∃ b, i b = i a := ⟨a,rfl⟩
  simp only [table, dif_pos ha, hinj ha.choose_spec]

theorem R.split (h : R i (fun a => x a ++ y a)) (hn : N i n)
    (hx : ∀ a, (x a).length = n a) : R i x ∧ R i y := by
  refine ⟨(h.take hn ?_).congr (fun a => List.take_left' (hx a)),
    (h.drop hn).congr (fun a => List.drop_left' (hx a))⟩
  simp [hx]

def join {k : ℕ} (g : Fin k → Bits) : Bits := (List.finRange k).flatMap g

theorem join_eq {k : ℕ} (g : Fin k → Bits) : join g = Blocks.flatten g := by
  rw [join, List.flatMap_def, Blocks.flatten, List.ofFn_eq_map]

theorem join_len {k n : ℕ} (g : Fin k → Bits) (hg : ∀ j, (g j).length = n) :
    (join g).length = k*n := by
  rw [join_eq]; exact Blocks.flatten_length g hg

theorem R.chunk {g : (a : α) → Fin (k a) → Bits} (h : R i (fun a => join (g a)))
    (hn : N i n) (hg : ∀ a j, (g a j).length = n a) :
    R (rowIn i k) (fun p => g p.1 p.2) := by
  have hl := (h.lift k).drop ((N.index i k).mul (hn.lift k))
  refine (hl.take (hn.lift k) ?_).congr ?_
  · intro p
    rw [List.length_drop, join_len _ (hg p.1)]
    have := Nat.mul_le_mul_right (n p.1) p.2.isLt
    rw [Nat.succ_mul] at this
    omega
  · intro p
    rw [join_eq]
    exact Blocks.block_flatten (g p.1) (hg p.1) p.2

theorem R.ofFn {f : (a : α) → Fin (k a) → Bool} (hk : N i k)
    (hf : R (rowIn i k) (fun a => [f a.1 a.2])) :
    R i (fun a => List.ofFn (f a)) := by
  refine (R.flat (f := fun a j => [f a j]) hk hf).congr ?_
  intro a
  rw [List.ofFn_eq_map]
  induction List.finRange (k a) with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem N.repeatFalse (hn : N i n) : R i (fun a => List.replicate (n a) false) := by
  refine (R.flat (f := fun _ _ => [false]) hn (R.const _ [false])).congr ?_
  intro a
  generalize h : List.finRange (n a) = l
  have he : l.length = n a := by rw [← h]; simp
  conv_rhs => rw [← he]
  clear h he
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.flatMap_cons, List.singleton_append, List.length_cons, List.replicate_succ]
    rw [ih]

theorem R.pad (h : R i x) (hn : N i n) (hle : ∀ a, (x a).length ≤ n a) :
    R i (fun a => padTo (x a) (n a)) := by
  refine (h.append (hn.sub h.len).repeatFalse).congr ?_
  intro a
  rw [padTo, List.take_of_length_le (hle a)]

theorem R.ofFnBit {f : (a : α) → Fin (k a) → Bool} (hf : R i (fun a => List.ofFn (f a))) :
    R (rowIn i k) (fun p => [f p.1 p.2]) := by
  refine ((hf.lift k).bit (N.index i k) (by intro p; simp)).congr ?_
  intro p
  simp

theorem countIP {k : ℕ} (f g : Fin k → Bool) :
    (∑ j, if f j && g j then 1 else 0) =
    (((List.ofFn f).zip (List.ofFn g)).filter (fun z => z.1 && z.2)).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons, List.filter_cons]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    split <;> simp_all [Nat.add_comm]

theorem R.ip {f g : (a : α) → Fin (k a) → Bool} (hk : N i k)
    (hf : R i (fun a => List.ofFn (f a))) (hg : R i (fun a => List.ofFn (g a))) :
    R i (fun a => [HILL.PRG.ip (List.ofFn (f a)) (List.ofFn (g a))]) := by
  have hc := hf.ofFnBit.and hg.ofFnBit
  have ht := hc.wordTest [true]
  have hh := N.sum (f := fun a j => if f a j && g a j then 1 else 0) hk
    (ht.num.congr (by intro p; simp))
  refine (R.ite ((N.const i 2).dvd hh) (R.const i [false]) (R.const i [true])).congr ?_
  intro a
  rw [HILL.PRG.ip, countIP, Nat.dvd_iff_mod_eq_zero]
  split
  · next h => simp [h]
  · next h =>
    simp only [List.cons.injEq, and_true, eq_comm (a := true), beq_iff_eq]
    omega

end Realizes
end HILL.PRG
/-
Average identities and the tape splitting lemma adapted from kmehltretter82,
Prove2Me submission 60ed1103-ce11-4840-9993-39c0c8f7a32d, Apache-2.0.
-/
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

end HILL.PRG.HybridTape
namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

noncomputable def avg {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ S, f x) / S.card

theorem avg_congr {α : Type*} (S : Finset α) {f g : α → ℝ}
    (h : ∀ x ∈ S, f x = g x) : avg S f = avg S g := by
  unfold avg
  exact congrArg (· / (S.card : ℝ)) (Finset.sum_congr rfl h)

theorem avg_const {α : Type*} (S : Finset α) (hS : S.Nonempty) (c : ℝ) :
    avg S (fun _ => c) = c := by
  have h : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  simp [avg, nsmul_eq_mul, h, mul_comm]

theorem avg_product {α β : Type*} (S : Finset α) (T : Finset β) (f : α × β → ℝ) :
    avg (S ×ˢ T) f = avg S (fun x => avg T (fun y => f (x, y))) := by
  simp only [avg, Finset.sum_product, Finset.card_product, Nat.cast_mul, Finset.sum_div, div_div, mul_comm]

theorem avg_swap {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℝ) :
    avg S (fun x => avg T (fun y => f x y)) =
      avg T (fun y => avg S (fun x => f x y)) := by
  simp only [avg, Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

theorem avg_append (m n : ℕ) (f : Bits → ℝ) :
    avg (cube (m + n)) f = avg (cube m) (fun x => avg (cube n) (fun y => f (x ++ y))) := by
  rw [← avg_product (cube m) (cube n) (fun z : Bits × Bits => f (z.1 ++ z.2))]
  unfold avg
  rw [← HybridTape.cube_append_image m n, Finset.sum_image (HybridTape.append_injOn m n),
    Finset.card_image_iff.mpr (HybridTape.append_injOn m n)]
  rfl

theorem avg_cube_zero (f : Bits → ℝ) : avg (cube 0) f = f [] := by
  have h : cube 0 = {[]} := by
    ext w
    simp [HybridTape.mem_cube_length]
  simp [h, avg]

noncomputable section

theorem avg_add {a b c : ℕ} (h : a = b+c) (f : Bits → ℝ) :
    avg (cube a) f = avg (cube b) (fun x => avg (cube c) (fun y => f (x ++ y))) := by
  rw [h, avg_append]

def X (x y : Bits) : Bits := List.zipWith Bool.xor x y

theorem xl {x y : Bits} {n : ℕ} (hx : x.length = n) (hy : y.length = n) :
    (X x y).length = n := by simp [X, hx, hy]

theorem xassoc (x y z : Bits) : X (X x y) z = X x (X y z) := by
  induction x generalizing y z with
  | nil => rfl
  | cons b x ih =>
    cases y with
    | nil => rfl
    | cons c y =>
      cases z with
      | nil => rfl
      | cons d z =>
        change (b ^^ c ^^ d) :: X (X x y) z = (b ^^ (c ^^ d)) :: X x (X y z)
        rw [ih, Bool.xor_assoc]

theorem xcomm (x y : Bits) : X x y = X y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons b x ih =>
    cases y with
    | nil => rfl
    | cons c y =>
      change (b ^^ c) :: X x y = (c ^^ b) :: X y x
      rw [ih, Bool.xor_comm]

theorem xcancel {x y : Bits} (h : x.length = y.length) : X x (X x y) = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [X]
  | cons b x ih =>
    cases y with
    | nil => simp at h
    | cons c y =>
      change (b ^^ (b ^^ c)) :: X x (X x y) = c :: y
      rw [ih (by simpa using h)]
      cases b <;> cases c <;> rfl

theorem xzero {x : Bits} {n : ℕ} (hx : x.length = n) : X (List.replicate n false) x = x := by
  subst n
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons, List.replicate_succ]
    change (false ^^ b) :: X (List.replicate x.length false) x = b :: x
    rw [ih, Bool.false_xor]

theorem avg_xor {x : Bits} {n : ℕ} (hx : x.length = n) (f : Bits → ℝ) :
    avg (cube n) (fun y => f (X x y)) = avg (cube n) f := by
  have hx' : ∀ y ∈ cube n, X x y ∈ cube n :=
    fun y hy => (mem_cube_length _ _).mpr (xl hx ((mem_cube_length _ _).mp hy))
  have hinv : ∀ y ∈ cube n, X x (X x y) = y := fun y hy =>
    xcancel (hx.trans ((mem_cube_length _ _).mp hy).symm)
  unfold avg
  congr 1
  exact Finset.sum_bij (fun y _ => X x y) hx'
    (fun y hy z hz he => by rw [← hinv y hy, he, hinv z hz])
    (fun y hy => ⟨X x y,hx' y hy,hinv y hy⟩) (fun _ _ => rfl)

def cut (k : ℕ) (x : Bits) : Bits := (x ++ List.replicate k true).take k
@[simp] theorem cut_len (k : ℕ) (x : Bits) : (cut k x).length = k := by simp [cut]
theorem cut_eq {k : ℕ} {x : Bits} (h : k ≤ x.length) : cut k x = x.take k :=
  List.take_append_of_le_length h
theorem cut_self {k : ℕ} {x : Bits} (h : x.length = k) : cut k x = x := by
  subst k
  rw [cut_eq le_rfl, List.take_length]

abbrev Row := Bits × Bits

def valid (t m : ℕ) (r : Row) : Prop := r.1.length = m*t ∧ r.2.length = m

def push (t : ℕ) (y x : Bits) (r : Row) : Row :=
  (X ((cut (1+t) y).drop 1) (x.take t) ++ r.1, (cut (1+t) y).take 1 ++ r.2)

def row (t : ℕ) (F : Bits → Bits) : ℕ → Bits → Row
  | 0, _ => ([],[])
  | m+1, x => push t (F (x.take t)) (x.drop t) (row t F m (x.drop t))

theorem row_cons (t : ℕ) (F : Bits → Bits) (m : ℕ) (u x : Bits) (hu : u.length = t) :
    row t F (m+1) (u ++ x) = push t (F u) x (row t F m x) := by
  rw [row, List.take_left' hu, List.drop_left' hu]

theorem next_lengths {t m : ℕ} {x : Bits} (hx : x.length = (m+1)*t) :
    (x.take t).length = t ∧ (x.drop t).length = m*t := by
  simp [hx, Nat.succ_mul]

theorem row_valid (t : ℕ) (F : Bits → Bits) (m : ℕ) (x : Bits)
    (hx : x.length = (m+1)*t) : valid t m (row t F m x) := by
  induction m generalizing x with
  | zero => simp [row,valid]
  | succ m ih =>
    have ht := (next_lengths hx).2
    obtain ⟨h1,h2⟩ := ih _ ht
    have h3 := (next_lengths ht).1
    simp [row, valid, push, X, h1, h2, h3, Nat.succ_mul, Nat.add_comm]
end
end HILL.PRG.Advice
namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
noncomputable section

/-- Masks are exactly uniform, even conditional on the first seed.
    There is no security assumption on the row evaluator here. -/
theorem row_masks (t : ℕ) (F : Bits → Bits) (m : ℕ) (f : Bits → Bits → ℝ) :
    avg (cube ((m+1)*t)) (fun x => f (x.take t) (row t F m x).1) =
      avg (cube t) (fun u => avg (cube (m*t)) (f u)) := by
  induction m generalizing f with
  | zero =>
    simp only [Nat.zero_add,Nat.one_mul,Nat.zero_mul,avg_cube_zero,row]
    apply avg_congr
    intro x hx
    rw [← (mem_cube_length _ _).mp hx, List.take_length]
  | succ m ih =>
    rw [avg_add (show (m+1+1)*t = t + (m+1)*t by ring)]
    apply avg_congr
    intro u hu
    have hu' := (mem_cube_length _ _).mp hu
    simp only [row_cons _ _ _ _ _ hu', List.take_left' hu', push]
    let z := (cut (1+t) (F u)).drop 1
    have hz : z.length = t := by simp [z]
    rw [ih (fun v w => f u (X z v ++ w)), avg_xor hz (fun v => avg (cube (m*t)) (fun w => f u (v ++ w)))]
    exact (avg_add (show (m+1)*t = t + m*t by ring) _).symm

def join (x y : Row) : Row := (x.1 ++ y.1, X x.2 y.2)

theorem join_assoc (x y z : Row) : join (join x y) z = join x (join y z) := by
  simp [join,xassoc,List.append_assoc]

def emptyRow (m : ℕ) : Row := ([], List.replicate m false)
theorem empty_join {m : ℕ} {r : Row} (h : r.2.length = m) : join (emptyRow m) r = r := by
  simp [join,emptyRow,xzero h]

def L (t m : ℕ) : ℕ := (m+1)*t

def table (t m : ℕ) (F : ℕ → Bits → Bits) : ℕ → ℕ → Bits → Row
  | 0, _, _ => emptyRow m
  | k+1, b, x => join (row t (F b) m (x.take (L t m)))
                        (table t m F k (b+1) (x.drop (L t m)))

theorem table_len (t m : ℕ) (F : ℕ → Bits → Bits) (k b : ℕ) (x : Bits)
    (hx : x.length = k * L t m) :
    (table t m F k b x).1.length = k * (m*t) ∧ (table t m F k b x).2.length = m := by
  induction k generalizing b x with
  | zero => simp [table,emptyRow]
  | succ k ih =>
    obtain ⟨ha,hb⟩ := next_lengths hx
    obtain ⟨hr,hs⟩ := row_valid t (F b) m _ ha
    obtain ⟨hp,hq⟩ := ih (b+1) _ hb
    rw [table]
    exact ⟨by simp [join,hr,hp,Nat.succ_mul,Nat.add_comm], xl hs hq⟩

theorem table_cons (t m : ℕ) (F : ℕ → Bits → Bits) (k b : ℕ) (u x : Bits)
    (hu : u.length = L t m) :
    table t m F (k+1) b (u ++ x) = join (row t (F b) m u) (table t m F k (b+1) x) := by
  rw [table,List.take_left' hu,List.drop_left' hu]

theorem table_add (t m : ℕ) (F : ℕ → Bits → Bits) (p q b : ℕ) (u x : Bits)
    (hu : u.length = p * L t m) (hx : x.length = q * L t m) :
    table t m F (p+q) b (u ++ x) =
      join (table t m F p b u) (table t m F q (b+p) x) := by
  induction p generalizing b u with
  | zero =>
    have hu' : u = [] := by simpa using hu
    rw [hu', List.nil_append, Nat.zero_add, table, Nat.add_zero, empty_join (table_len _ _ _ _ _ x hx).2]
  | succ p ih =>
    obtain ⟨ha,hb⟩ := next_lengths hu
    have he : u ++ x = u.take (L t m) ++ (u.drop (L t m) ++ x) := by
      rw [← List.append_assoc, List.take_append_drop]
    rw [Nat.succ_add,he,table_cons _ _ _ _ _ _ _ ha,ih (b+1) _ hb, table, 
      join_assoc, show b+1+p = b+(p+1) by omega]

theorem table_masks (t m : ℕ) (F : ℕ → Bits → Bits) (k b : ℕ) (f : Bits → ℝ) :
    avg (cube (k*L t m)) (fun x => f (table t m F k b x).1) =
    avg (cube (k*(m*t))) f := by
  induction k generalizing b f with
  | zero => simp [table,emptyRow,avg_cube_zero]
  | succ k ih =>
    rw [avg_add (show (k+1)*L t m = L t m + k*L t m by ring)]
    calc
      _ = avg (cube (L t m)) (fun u =>
            avg (cube (k*(m*t))) (fun w => f ((row t (F b) m u).1 ++ w))) := by
              apply avg_congr
              intro u hu
              simp only [table_cons t m F k b u _ ((mem_cube_length _ _).mp hu),join]
              exact ih _ (fun w => f ((row t (F b) m u).1 ++ w))
      _ = _ := by
        rw [L, row_masks t (F b) m (fun _ v => avg (cube (k*(m*t))) (fun w => f (v ++ w))),
          avg_const _ (cube_nonempty _)]
        exact (avg_add (show (k+1)*(m*t) = (m*t) + k*(m*t) by ring) _).symm

end
end HILL.PRG.Advice
namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
noncomputable section
def outer (t m k : ℕ) (F : ℕ → Bits → Bits) (x : Bits) : Bits :=
  let z := table t m F k 0 x
  z.1 ++ z.2

theorem outer_len (t m k : ℕ) (F : ℕ → Bits → Bits) (x : Bits) (hx : x.length = k*L t m) :
    (outer t m k F x).length = k*(m*t)+m := by
  obtain ⟨h1,h2⟩ := table_len t m F k 0 x hx
  simp [outer,h1,h2]

def wrap (t m p q : ℕ) (F : ℕ → Bits → Bits) (u v : Bits) (r : Row) : Bits :=
  let w := join (table t m F p 0 u) (join r (table t m F q (p+1) v))
  w.1 ++ w.2

def test (t m p q : ℕ) (F : ℕ → Bits → Bits) (f : Bits → ℝ) (r : Row) : ℝ :=
  avg (cube (p*L t m)) fun u =>
    avg (cube (q*L t m)) fun v => f (wrap t m p q F u v r)

theorem test_real (t m p q : ℕ) (F : ℕ → Bits → Bits) (f : Bits → ℝ) :
    avg (cube ((p+(q+1))*L t m)) (fun x => f (outer t m (p+(q+1)) F x)) =
      avg (cube (L t m)) (fun x => test t m p q F f (row t (F p) m x)) := by
  rw [avg_add (show (p+(q+1))*L t m = p*L t m + (q+1)*L t m by ring)]
  unfold test
  rw [avg_swap (cube (L t m)) (cube (p*L t m))]
  apply avg_congr
  intro u hu
  rw [avg_add (show (q+1)*L t m = L t m + q*L t m by ring)]
  apply avg_congr
  intro x hx
  apply avg_congr
  intro v hv
  have hx' := (mem_cube_length _ _).mp hx
  have hv' := (mem_cube_length _ _).mp hv
  have hlen : (x ++ v).length = (q+1)*L t m := by rw [List.length_append,hx',hv'];ring
  simp only [outer, table_add t m F p (q+1) 0 u (x ++ v) ((mem_cube_length _ _).mp hu) hlen,
    Nat.zero_add, table_cons t m F q p x v hx', wrap]

theorem test_random (t m p q : ℕ) (F : ℕ → Bits → Bits) (f : Bits → ℝ) :
    avg (cube (m*t)) (fun a => avg (cube m) (fun b => test t m p q F f (a,b))) =
      avg (cube ((p+(q+1))*(m*t)+m)) f := by
  unfold test
  simp_rw [avg_swap (cube m) (cube (p*L t m)), avg_swap (cube m) (cube (q*L t m))]
  rw [avg_swap (cube (m*t)) (cube (p*L t m))]
  let g (a : Bits) := avg (cube m) (fun b => f (a ++ b))
  calc
    _ = avg (cube (p*L t m)) (fun u => avg (cube (m*t)) (fun a =>
        avg (cube (q*L t m)) (fun v =>
          g ((table t m F p 0 u).1 ++ (a ++ (table t m F q (p+1) v).1))))) := by
          apply avg_congr; intro u hu
          apply avg_congr; intro a _
          apply avg_congr; intro v hv
          let pre := table t m F p 0 u
          let post := table t m F q (p+1) v
          have he : (X pre.2 post.2).length = m :=
            xl (table_len _ _ _ _ _ u ((mem_cube_length _ _).mp hu)).2
              (table_len _ _ _ _ _ v ((mem_cube_length _ _).mp hv)).2
          have hx (b : Bits) : X pre.2 (X b post.2) = X (X pre.2 post.2) b := by
            rw [xassoc, xcomm b post.2]
          change avg (cube m) (fun b => f ((pre.1 ++ (a ++ post.1)) ++ X pre.2 (X b post.2))) = _
          simp only [hx]
          exact avg_xor he (fun b => f ((pre.1 ++ (a ++ post.1)) ++ b))
    _ = _ := by
          have hpost (u a : Bits) := table_masks t m F q (p+1) (fun w =>
            g ((table t m F p 0 u).1 ++ (a ++ w)))
          simp_rw [hpost]
          rw [table_masks t m F p 0 (fun w => avg (cube (m*t)) (fun a =>
            avg (cube (q*(m*t))) (fun b => g (w ++ (a ++ b)))))]
          rw [avg_append _ m f,avg_add (show (p+(q+1))*(m*t) = p*(m*t) + (m*t + q*(m*t)) by ring)]
          simp_rw [avg_append (m*t) (q*(m*t))]
          rfl

def hy (t m : ℕ) (F : Bits → Bits) (f : Row → ℝ) (i : ℕ) : ℝ :=
  avg (cube (i*t)) fun a =>
    avg (cube i) fun b =>
      avg (cube (L t (m-i))) fun x =>
        let z := row t F (m-i) x
        f (a ++ z.1,b ++ z.2)

theorem hy_zero (t m : ℕ) (F : Bits → Bits) (f : Row → ℝ) :
    hy t m F f 0 = avg (cube (L t m)) (fun x => f (row t F m x)) := by
  simp [hy,avg_cube_zero]

theorem hy_end (t m : ℕ) (F : Bits → Bits) (f : Row → ℝ) :
    hy t m F f m = avg (cube (m*t)) (fun a => avg (cube m) (fun b => f (a,b))) := by
  simp [hy,row,avg_const _ (cube_nonempty _)]

def sp (t m i : ℕ) (F : Bits → Bits) (y a b x : Bits) : Row :=
  let z := push t y x (row t F (m-(i+1)) x)
  (a ++ z.1,b ++ z.2)

def challenge (t m i : ℕ) (F : Bits → Bits) (f : Row → ℝ) (y : Bits) : ℝ :=
  avg (cube (i*t)) fun a =>
    avg (cube i) fun b =>
      avg (cube (L t (m-(i+1)))) fun x => f (sp t m i F y a b x)

theorem challenge_real (t m i : ℕ) (hi : i < m) (F : Bits → Bits) (f : Row → ℝ) :
    avg (cube t) (fun u => challenge t m i F f (F u)) = hy t m F f i := by
  unfold challenge hy
  rw [avg_swap (cube t) (cube (i*t))]
  apply avg_congr; intro a _
  rw [avg_swap (cube t) (cube i)]
  apply avg_congr; intro b _
  rw [avg_add (show L t (m-i) = t + L t (m-(i+1)) by
    rw [show m-i = m-(i+1)+1 by omega]; unfold L; ring)]
  apply avg_congr; intro u hu
  apply avg_congr; intro x _
  rw [show m-i = m-(i+1)+1 by omega]
  rw [row_cons _ _ _ _ _ ((mem_cube_length _ _).mp hu)]
  rfl

end
end HILL.PRG.Advice
namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
noncomputable section

theorem avg_cut (j n : ℕ) (hle : j ≤ n) (f : Bits → ℝ) :
    avg (cube n) (fun y => f (cut j y)) = avg (cube j) f := by
  rw [avg_add (show n = j + (n-j) by omega)]
  apply avg_congr
  intro u hu
  have hl := (mem_cube_length _ _).mp hu
  have he : ∀ z : Bits, cut j (u ++ z) = u := by
    intro z
    rw [cut_eq (by rw [List.length_append,hl];omega),List.take_left' hl]
  simp [he, avg_const _ (cube_nonempty _)]

theorem challenge_rand (t m i : ℕ) (hi : i < m) (F : Bits → Bits) (f : Row → ℝ)
    (l : ℕ) (hl : t < l) :
    avg (cube l) (fun y => challenge t m i F f y) = hy t m F f (i+1) := by
  have hh : ∀ y : Bits, challenge t m i F f y = challenge t m i F f (cut (1+t) y) := by
    intro y
    simp only [challenge,sp,push,cut_self (cut_len (1+t) y)]
  have ha : avg (cube l) (fun y => challenge t m i F f y) =
      avg (cube (1+t)) (challenge t m i F f) :=
    (avg_congr _ (fun y _ => hh y)).trans (avg_cut _ _ (by omega) _)
  rw [ha]
  unfold hy challenge
  rw [avg_swap (cube (1+t)) (cube (i*t)),
    avg_add (show (i+1)*t = i*t + t by ring)]
  apply avg_congr; intro a _
  rw [avg_swap (cube (1+t)) (cube i)]
  simp_rw [avg_append i 1]
  rw [avg_swap (cube t) (cube i)]
  apply avg_congr; intro b _
  rw [avg_append,avg_swap (cube t) (cube 1)]
  apply avg_congr; intro e he
  rw [avg_swap (cube t) (cube (L t (m-(i+1)))),
    avg_swap (cube t) (cube (L t (m-(i+1))))]
  apply avg_congr; intro x hx
  have ht := (next_lengths (show x.length = (m-(i+1)+1)*t from (mem_cube_length _ _).mp hx)).1
  have he' := (mem_cube_length _ _).mp he
  let r := row t F (m-(i+1)) x
  calc
    _ = avg (cube t) (fun u => f (a ++ X (x.take t) u ++ r.1,b ++ e ++ r.2)) := by
        apply avg_congr; intro u hu
        have hu' := (mem_cube_length _ _).mp hu
        have hey : (e ++ u).length = 1+t := by simp [he',hu']
        simp only [sp,push,cut_self hey,List.take_left' he',List.drop_left' he',
          xcomm u (x.take t),r,List.append_assoc]
    _ = _ := avg_xor ht (fun z => f (a ++ z ++ r.1,b ++ e ++ r.2))

end
end HILL.PRG.Advice
namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
noncomputable section
theorem sum_lawOn_mul {α β : Type*} [DecidableEq β]
    (S : Finset α) (Y : Finset β) (f : α → β)
    (hY : ∀ x ∈ S, f x ∈ Y) (payoff : β → ℝ) :
    ∑ y ∈ Y, lawOn S f y * payoff y = (∑ x ∈ S, payoff (f x)) / S.card := by
  classical
  have hWeight (y : β) : ((S.filter fun x => f x = y).card : ℝ) * payoff y =
      ∑ x ∈ S, if f x = y then payoff y else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp only [lawOn, div_mul_eq_mul_div, hWeight, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  simp [Finset.sum_ite_eq, hY x hx]

theorem uniformProb_eq_sum {α : Type*} [DecidableEq α]
    (S : Finset α) (e : α → Prop) [DecidablePred e] :
    uniformProb S e = (∑ x ∈ S, if e x then (1 : ℝ) else 0) / S.card := by
  simp [uniformProb]

theorem adv_eq (A : Adv) (a : ℕ → ℕ) (n t l : ℕ) (F : Bits → Bits)
    (hF : ∀ x ∈ cube t, (F x).length = l) :
    advantage A n a l (lawOn (cube t) F) (uniformBits l) =
      |avg (cube t) (fun x => acceptProb A n a (F x)) - avg (cube l) (acceptProb A n a)| := by
  simp only [advantage,uniformBits,sub_mul,Finset.sum_sub_distrib]
  rw [sum_lawOn_mul _ _ F (fun x hx => (mem_cube_length _ _).mpr (hF x hx)),
    sum_lawOn_mul _ _ id (fun _ hx => hx)]
  rfl

/-- A distinguished row at index p, with q subsequent rows.
    The first sample segment contains the already randomized masks,
    the second the corresponding independent parity bits. -/
def raw (t m p q i c : ℕ) : ℕ :=
  i*t + (i + (L t (m-(i+1)) + (p*L t m + (q*L t m + c))))

def tape (t m p q i c : ℕ) : ℕ := Nat.pair i (raw t m p q i c)
def spare (t m p q i c : ℕ) : ℕ := tape t m p q i c - raw t m p q i c
theorem tape_eq (t m p q i c : ℕ) :
    tape t m p q i c =
      i*t + (i + (L t (m-(i+1)) + (p*L t m + (q*L t m + (c + spare t m p q i c))))) := by
  have := Nat.right_le_pair i (raw t m p q i c)
  unfold spare tape
  simpa only [raw,Nat.add_assoc] using
    (Nat.add_sub_of_le this).symm

def testBit (A : Adv) (n : ℕ) (a : ℕ → ℕ) (y r : Bits) : ℝ :=
  if A.run (encAdvice n (a n) (y ++ r)) = [true] then 1 else 0

theorem accept_eq (A : Adv) (n : ℕ) (a : ℕ → ℕ) (y : Bits) :
    acceptProb A n a y = avg (cube (A.coins n)) (testBit A n a y) := by
  rw [acceptProb,uniformProb_eq_sum]
  rfl

abbrev Z : ℕ → ℕ := fun _ => 0

def acts (A B : Adv) (n t m p q i : ℕ) (F : ℕ → Bits → Bits) (y : Bits) : Prop :=
  B.coins n = tape t m p q i (A.coins n) ∧
  ∀ a b x u v r w : Bits, a.length = i*t → b.length = i →
    x.length = L t (m-(i+1)) → u.length = p*L t m → v.length = q*L t m →
    r.length = A.coins n → w.length = spare t m p q i (A.coins n) →
    B.run (encAdvice n p (y ++ (a ++ (b ++ (x ++ (u ++ (v ++ (r ++ w)))))))) =
      A.run (encAdvice n 0 (wrap t m p q F u v (sp t m i (F p) y a b x) ++ r))

theorem sim_eq (A B : Adv) (a' : ℕ → ℕ) (n t m p q i : ℕ) (F : ℕ → Bits → Bits)
    (y : Bits) (ha : a' n = p) (h : acts A B n t m p q i F y) :
    acceptProb B n a' y =
      challenge t m i (F p) (test t m p q F (acceptProb A n Z)) y := by
  rw [accept_eq,h.1,tape_eq]
  unfold challenge test
  simp_rw [avg_append,accept_eq A n Z]
  apply avg_congr; intro a ha'
  apply avg_congr; intro b hb
  apply avg_congr; intro x hx
  apply avg_congr; intro u hu
  apply avg_congr; intro v hv
  apply avg_congr; intro r hr
  rw [← avg_const _ (cube_nonempty (spare t m p q i (A.coins n))) (testBit A n Z _ r)]
  apply avg_congr; intro w hw
  unfold testBit
  rw [ha,h.2 a b x u v r w ((mem_cube_length _ _).mp ha') ((mem_cube_length _ _).mp hb)
    ((mem_cube_length _ _).mp hx) ((mem_cube_length _ _).mp hu) ((mem_cube_length _ _).mp hv)
    ((mem_cube_length _ _).mp hr) ((mem_cube_length _ _).mp hw)]
end
end HILL.PRG.Advice
namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
noncomputable section
/-- The finite reduction uses no assumptions on the behavior of off-advice calls. -/
def prof (A : Adv) (n t m p q : ℕ) (F : ℕ → Bits → Bits) (i : ℕ) : ℝ :=
  hy t m (F p) (test t m p q F (acceptProb A n Z)) i

theorem sim_step (A B : Adv) (a : ℕ → ℕ) (n t l m p q i : ℕ) (F : ℕ → Bits → Bits)
    (ha : a n = p) (hi : i < m) (hl : t < l)
    (hF : ∀ x ∈ cube t, (F p x).length = l)
    (h : ∀ y : Bits, y.length = l → acts A B n t m p q i F y) :
    advantage B n a l (lawOn (cube t) (F p)) (uniformBits l) =
      |prof A n t m p q F (i+1) - prof A n t m p q F i| := by
  rw [adv_eq _ _ _ _ _ _ hF,abs_sub_comm]
  unfold prof
  let f := test t m p q F (acceptProb A n Z)
  have hy : avg (cube l) (acceptProb B n a) = hy t m (F p) f (i+1) := by
    rw [← challenge_rand _ _ _ hi _ _ l hl]
    exact avg_congr _ fun y hy => sim_eq A B a n t m p q i F y ha (h y ((mem_cube_length _ _).mp hy))
  have hx : avg (cube t) (fun x => acceptProb B n a (F p x)) = Advice.hy t m (F p) f i := by
    rw [← challenge_real _ _ _ hi]
    exact avg_congr _ fun x hx => sim_eq A B a n t m p q i F (F p x) ha (h _ (hF x hx))
  rw [hx,hy]

theorem sim_gap (A : Adv) (n t m k p q : ℕ) (F : ℕ → Bits → Bits) (hk : k = p+(q+1)) :
    advantage A n Z (k*(m*t)+m) (lawOn (cube (k*L t m)) (outer t m k F))
      (uniformBits (k*(m*t)+m)) =
      |prof A n t m p q F m - prof A n t m p q F 0| := by
  subst k
  rw [adv_eq _ _ _ _ _ _ (fun x hx => outer_len _ _ _ _ x ((mem_cube_length _ _).mp hx)),abs_sub_comm]
  unfold prof
  rw [hy_end,hy_zero,test_real _ _ p q,test_random]

theorem hybridStepSelection :
  ∀ (p : ℕ → ℝ) (k : ℕ), 0 < k →
    ∃ i : ℕ, i < k ∧ |p k - p 0| ≤ (k : ℝ) * |p (i + 1) - p i| := by
  intro p k hk
  let d := fun i : ℕ => |p (i+1) - p i|
  obtain ⟨i, hi, hd⟩ := Finset.exists_max_image (Finset.range k) d (Finset.nonempty_range_iff.mpr hk.ne')
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  calc
    _ = |∑ j ∈ Finset.range k, (p (j+1) - p j)| := congrArg abs (Finset.sum_range_sub p k).symm
    _ ≤ ∑ j ∈ Finset.range k, d j := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range k, d i := Finset.sum_le_sum hd
    _ = _ := by simp [d]

theorem negligibleNatMul :
    ∀ (q : ℕ → ℕ) (u : ℕ → ℝ), IsPoly q → Negligible u →
      Negligible (fun n => (q n : ℝ) * u n) := by
  intro q u hq hu j
  obtain ⟨c, hc⟩ := hq
  obtain ⟨N, hN⟩ := hu (j+c+1)
  refine ⟨max N (2*c+1), ?_⟩
  intro n hn
  have hN' : N ≤ n := (le_max_left _ _).trans hn
  have hn' : 2*c+1 ≤ n := (le_max_right _ _).trans hn
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega : 1 ≤ n)
  have hp : 0 < (n : ℝ) ^ j := pow_pos (by linarith) _
  have hqpow : (q n : ℝ) ≤ (n : ℝ) ^ (c+1) := by
    calc
      _ ≤ (c : ℝ) * (n : ℝ)^c + c := by exact_mod_cast hc n
      _ ≤ (c : ℝ) * (n : ℝ)^c + (c : ℝ) * (n : ℝ)^c :=
        add_le_add_right (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hnR)) _
      _ = (2 * (c : ℝ)) * (n : ℝ)^c := by ring
      _ ≤ (n : ℝ) * (n : ℝ)^c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2*c ≤ n by omega)) (by positivity)
      _ = _ := by rw [pow_succ, mul_comm]
  change (q n : ℝ) * u n < 1 / (n : ℝ)^j
  by_cases h0 : q n = 0
  · rw [h0, Nat.cast_zero, zero_mul]
    exact one_div_pos.mpr hp
  have hlt := mul_lt_mul_of_pos_left (hN n hN') (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0) : (0:ℝ) < q n)
  refine hlt.trans_le ((mul_le_mul_of_nonneg_right hqpow (by positivity)).trans_eq ?_)
  have hDen : (n : ℝ)^(j+c+1) = (n : ℝ)^j * (n : ℝ)^(c+1) := by
    exact (congrArg (fun i : ℕ => (n : ℝ)^i) (by omega : j+c+1 = j+(c+1))).trans (pow_add _ _ _)
  rw [hDen, mul_one_div]
  simpa only [one_mul] using
    mul_div_mul_right (1 : ℝ) ((n : ℝ)^j) (show (n : ℝ)^(c+1) ≠ 0 by positivity)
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

theorem ispoly_of_param : ∀ k, PTimeParam k → IsPoly k := by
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

theorem p_add {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p n + q n) :=
  isPoly_of_le (fun _ => Nat.add_le_pair _ _) (isPoly_pair hp hq)

theorem p_mul {p q : ℕ → ℕ} (hp : IsPoly p) (hq : IsPoly q) :
    IsPoly (fun n => p n * q n) := by
  apply isPoly_of_le _ (isPoly_pair hp hq)
  intro n
  have he := Nat.max_sq_add_min_le_pair (p n) (q n)
  have h : p n * q n ≤ max (p n) (q n) * max (p n) (q n) :=
    Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  rw [← sq] at h
  exact h.trans ((Nat.le_add_right _ _).trans he)

theorem p_one : IsPoly (fun _ => 1) := ⟨1,fun _ => Nat.le_add_left _ _⟩

theorem p_tape {t m p q i c : ℕ → ℕ} (ht : IsPoly t) (hm : IsPoly m)
    (hp : IsPoly p) (hq : IsPoly q) (hi : IsPoly i) (hc : IsPoly c) :
    IsPoly (fun n => tape (t n) (m n) (p n) (q n) (i n) (c n)) := by
  have hl := p_mul (p_add hm p_one) ht
  have hl' : IsPoly (fun n => L (t n) (m n - (i n + 1))) :=
    isPoly_of_le (fun n => Nat.mul_le_mul_right (t n)
      (Nat.add_le_add_right (Nat.sub_le _ _) _)) hl
  exact isPoly_pair hi (p_add (p_mul hi ht)
    (p_add hi (p_add hl' (p_add (p_mul hp hl) (p_add (p_mul hq hl) hc)))))

def calls (M : Bits → Bits) (n i : ℕ) (x : Bits) : Bits := M (encAdvice n i x)

def gen (t m k : ℕ → ℕ) (M : Bits → Bits) : FunEns where
  t n := k n * L (t n) (m n)
  ℓ n := k n * (m n*t n) + m n
  f _ n := outer (t n) (m n) (k n) (calls M n)

def Simulators (G : FunEns) (a m k : ℕ → ℕ) (M : Bits → Bits) : Prop :=
  ∀ (A : Adv) (i : ℕ → ℕ), (∀ n, i n < m n) →
    ∃ B : Adv, ∀ n, ∀ y : Bits, y.length = G.ℓ n →
      acts A B n (G.t n) (m n) (a n) (k n - (a n + 1)) (i n) (calls M n) y

theorem secure (G : FunEns) (a m k : ℕ → ℕ) (M : Bits → Bits)
    (hG : IsPRG G a) (hm : IsPoly m) (hpos : ∀ n, 0 < m n)
    (hk : ∀ n, a n < k n)
    (he : ∀ n x, x ∈ cube (G.t n) →
      M (encAdvice n (a n) x) = G.f (a n) n x ∧ (G.f (a n) n x).length = G.ℓ n)
    (hs : Simulators G a m k M) :
    CompIndist Z (gen G.t m k M).ℓ ((gen G.t m k M).law Z)
      (fun n => uniformBits ((gen G.t m k M).ℓ n)) := by
  intro A
  let q := fun n => k n - (a n + 1)
  let P := fun n => prof A n (G.t n) (m n) (a n) (q n) (calls M n)
  choose i hi hd using fun n => hybridStepSelection (P n) (m n) (hpos n)
  obtain ⟨B,hB⟩ := hs A i hi
  have hind := hG.2.2 B
  have hn := negligibleNatMul _ _ hm hind
  intro d
  obtain ⟨N,hN⟩ := hn d
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn' : 1 ≤ n := by omega
  have hkn := hk n
  have hlen (x : Bits) (hx : x ∈ cube (G.t n)) : (calls M n (a n) x).length = G.ℓ n := by
    rw [calls,(he n x hx).1,(he n x hx).2]
  have hstep := sim_step A B a n _ _ (m n) _ (q n) _ (calls M n) rfl (hi n)
    (hG.2.1 n hn') hlen (hB n)
  have law : G.law a n = lawOn (cube (G.t n)) (calls M n (a n)) := by
    funext y
    unfold FunEns.law lawOn
    rw [Finset.filter_congr (show ∀ x ∈ cube (G.t n), G.f (a n) n x = y ↔ calls M n (a n) x = y
      from fun x hx => by rw [calls,(he n x hx).1])]
  rw [← law] at hstep
  have hgap := sim_gap A n (G.t n) (m n) (k n) (a n) (q n) (calls M n)
    (by unfold q; omega)
  refine lt_of_le_of_lt ?_ (hN n (by omega))
  change advantage A n Z _ (lawOn (cube _) (outer _ _ _ _)) _ ≤ (m n : ℝ) * _
  dsimp only [gen]
  rw [hgap,hstep]
  exact hd n

end
end HILL.PRG.Advice

namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
noncomputable section
open CLRS.Chapter34.Turing.PolyBuilder
open Realizes

def parity : Bits → Bool
  | [] => false
  | b :: w => b ^^ parity w

def paritySpec : StatefulFlatMapSpec Bool Bool Bool where
  initial := false
  action s b := ([], s ^^ b)
  finish s := [s]

theorem parity_pt : PolyTimeComputable (fun w => [parity w]) := by
  have he (w : Bits) (s : Bool) :
      rewriteStatefulFlatMapFrom paritySpec s w = [s ^^ parity w] := by
    induction w generalizing s with
    | nil => simp [parity]; rfl
    | cons b w ih =>
      change rewriteStatefulFlatMapFrom paritySpec (s ^^ b) w = _
      rw [ih,parity,Bool.xor_assoc]
  have eq : rewriteStatefulFlatMap paritySpec = (fun w => [parity w]) := by
    funext w
    change rewriteStatefulFlatMapFrom paritySpec false w = _
    rw [he,Bool.false_xor]
  rw [← eq]
  exact ⟨statefulFlatMap_computableInPolyTime _⟩

variable {α : Type} {i x y : α → Bits} {n t m k b : α → ℕ}

theorem pt_cut (hn : N i n) (hx : R i x) : R i (fun a => cut (n a) (x a)) :=
  (hx.append hn.word).take hn (by intro a; simp)

theorem pt_xor (hx : R i x) (hy : R i y) (hn : N i n)
    (hex : ∀ a, (x a).length = n a) (hey : ∀ a, (y a).length = n a) :
    R i (fun a => X (x a) (y a)) := by
  have h1 := (hx.lift n).bit (N.index i n) (by intro p; simp [hex])
  have h2 := (hy.lift n).bit (N.index i n) (by intro p; simp [hey])
  let v := fun (a : α) (j : Fin (n a)) =>
    (x a)[j.val]'(by simp [hex]) ^^ (y a)[j.val]'(by simp [hey])
  have h3 : R (rowIn i n) (fun p => [v p.1 p.2]) :=
    ((h1.append h2).run parity_pt).congr (by intro p; simp [v,parity])
  refine (R.ofFn (f := v) hn h3).congr ?_
  intro a
  apply List.ext_getElem
  · simp [X,hex,hey]
  · intro j hj hj'
    simp [v,X]

theorem pt_param {g : ℕ → ℕ} (hg : PTimeParam g) (hn : N i n) :
    N i (fun a => g (n a)) :=
  (hn.word.run hg.2).congr (by simp)

theorem pt_L (ht : N i t) (hm : N i m) : N i (fun a => L (t a) (m a)) :=
  (hm.add (N.const i 1)).mul ht

def chunk (t j : ℕ) (x : Bits) := (x.drop (j*t)).take t
theorem chunk_len {t j k : ℕ} {x : Bits} (hx : x.length = k*t) (hj : j < k) :
    (chunk t j x).length = t := Blocks.block_length hx ⟨j,hj⟩

theorem pt_chunk {j : α → ℕ} (ht : N i t) (hj : N i j) (hx : R i x)
    (he : ∀ a, (x a).length = k a * t a) (hle : ∀ a, j a < k a) :
    R i (fun a => chunk (t a) (j a) (x a)) := by
  refine (hx.drop (hj.mul ht)).take ht ?_
  intro a
  rw [List.length_drop,he]
  have h := Nat.mul_le_mul_right (t a) (hle a)
  rw [Nat.succ_mul] at h
  omega

theorem chunk_succ (t j : ℕ) (x : Bits) :
    chunk t (j+1) x = chunk t j (x.drop t) := by
  simp only [chunk,Nat.succ_mul,List.drop_drop,Nat.add_comm t]

def pairAt (t : ℕ) (F : Bits → Bits) (x : Bits) (j : ℕ) : Row :=
  let z := cut (1+t) (F (chunk t j x))
  (X (z.drop 1) (chunk t (j+1) x), z.take 1)

theorem pairAt_succ (t : ℕ) (F : Bits → Bits) (x : Bits) (j : ℕ) :
    pairAt t F x (j+1) = pairAt t F (x.drop t) j := by
  unfold pairAt
  rw [chunk_succ t (j+1), chunk_succ t j]

theorem row_flat (t : ℕ) (F : Bits → Bits) (m : ℕ) (x : Bits) :
    row t F m x =
      ((List.finRange m).flatMap (fun j => (pairAt t F x j.val).1),
       (List.finRange m).flatMap (fun j => (pairAt t F x j.val).2)) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [row,ih]
    simp only [List.finRange_succ,List.flatMap_cons,List.flatMap_map,Function.comp_def,
      Fin.val_succ,pairAt_succ]
    simp [pairAt,chunk,push]

end
end HILL.PRG.Advice

namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
noncomputable section
open Realizes
variable {α : Type} {i x y : α → Bits} {n t m k b : α → ℕ} {M : Bits → Bits}

def RR (i : α → Bits) (r : α → Advice.Row) : Prop :=
  R i (fun a => (r a).1) ∧ R i (fun a => (r a).2)

theorem pt_row (hM : PolyTimeComputable M) (ht : N i t) (hn : N i n) (hb : N i b)
    (hm : N i m) (hx : R i x) (he : ∀ a, (x a).length = L (t a) (m a)) :
    RR i (fun a => row (t a) (calls M (n a) (b a)) (m a) (x a)) := by
  let r (a : α) (j : Fin (m a)) := pairAt (t a) (calls M (n a) (b a)) (x a) j.val
  have hm' := N.index i m
  have h1 := N.const (rowIn i m) 1
  have hc := pt_chunk (k := fun p : Realizes.Row m => m p.1 + 1) (ht.lift m) hm'
    (hx.lift m) (fun p => he p.1) (fun p => Nat.lt_succ_of_lt p.2.isLt)
  have hc' := pt_chunk (k := fun p : Realizes.Row m => m p.1 + 1) (ht.lift m) (hm'.add h1)
    (hx.lift m) (fun p => he p.1) (fun p => Nat.succ_lt_succ p.2.isLt)
  have hz := pt_cut (h1.add (ht.lift m)) (((hn.lift m).encA (hb.lift m) hc).run hM)
  have hp : R (rowIn i m) (fun p => (r p.1 p.2).1) :=
    pt_xor (hz.drop h1) hc' (ht.lift m) (by simp) (fun p =>
      chunk_len (he p.1) (Nat.succ_lt_succ p.2.isLt))
  have hq : R (rowIn i m) (fun p => (r p.1 p.2).2) :=
    hz.take h1 (by simp)
  simp only [RR,row_flat]
  exact ⟨R.flat (f := fun a j => (r a j).1) hm hp, R.flat (f := fun a j => (r a j).2) hm hq⟩

def tabAt (t m : ℕ) (F : ℕ → Bits → Bits) (b : ℕ) (x : Bits) (j : ℕ) : Advice.Row :=
  row t (F (b+j)) m (chunk (L t m) j x)

theorem tabAt_succ (t m : ℕ) (F : ℕ → Bits → Bits) (b : ℕ) (x : Bits) (j : ℕ) :
    tabAt t m F b x (j+1) = tabAt t m F (b+1) (x.drop (L t m)) j := by
  rw [tabAt,chunk_succ,tabAt,show b+(j+1)=b+1+j by omega]

theorem table_flat (t m : ℕ) (F : ℕ → Bits → Bits) (k b : ℕ) (x : Bits) :
    (table t m F k b x).1 =
    (List.finRange k).flatMap (fun j => (tabAt t m F b x j.val).1) := by
  induction k generalizing b x with
  | zero => rfl
  | succ k ih =>
    simp only [table,join,ih,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
      Function.comp_def,Fin.val_succ,tabAt_succ]
    simp [tabAt,chunk]

theorem table_bit (t m : ℕ) (F : ℕ → Bits → Bits) (k b : ℕ) (x : Bits)
    (hx : x.length = k * L t m) (u : Fin m) :
    (table t m F k b x).2[u.val]'(by rw [(table_len _ _ _ _ _ _ hx).2]; exact u.isLt) =
    parity ((List.finRange k).map (fun j =>
      (tabAt t m F b x j.val).2[u.val]'(by
        exact u.isLt.trans_eq (row_valid t (F (b+j.val)) m _ (chunk_len hx j.isLt)).2.symm))) := by
  induction k generalizing b x with
  | zero => simp [table, emptyRow, parity]
  | succ k ih =>
    obtain ⟨hl,hr⟩ := next_lengths hx
    simp only [table,join,X,List.getElem_zipWith,List.finRange_succ,List.map_cons,List.map_map,
      parity,Function.comp_def,Fin.val_succ]
    rw [ih (b+1) _ hr]
    congr 1
    · simp [tabAt,chunk]
    · apply congrArg parity
      apply List.map_congr_left
      intro j _
      simp only [tabAt_succ]

end
end HILL.PRG.Advice


namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
noncomputable section
open Realizes
variable {α : Type} {i x y : α → Bits} {n t m k b : α → ℕ} {M : Bits → Bits}

theorem pt_table (hM : PolyTimeComputable M) (ht : N i t) (hn : N i n) (hb : N i b)
    (hm : N i m) (hk : N i k) (hx : R i x) (he : ∀ a, (x a).length = k a * L (t a) (m a)) :
    RR i (fun a => table (t a) (m a) (calls M (n a)) (k a) (b a) (x a)) := by
  let r (a : α) (j : Fin (k a)) := tabAt (t a) (m a) (calls M (n a)) (b a) (x a) j.val
  let u (a : α) := table (t a) (m a) (calls M (n a)) (k a) (b a) (x a)
  have hru (a : α) (j : Fin (k a)) : (r a j).2.length = m a :=
    (row_valid _ _ _ _ (chunk_len (he a) j.isLt)).2
  have hu (a : α) : (u a).2.length = m a := (table_len _ _ _ _ _ _ (he a)).2
  constructor
  · have hc := pt_chunk (k := fun p : Realizes.Row k => k p.1)
      ((pt_L ht hm).lift k) (N.index i k) (hx.lift k)
      (fun p => he p.1) (fun p => p.2.isLt)
    have hr := pt_row hM (ht.lift k) (hn.lift k) ((hb.lift k).add (N.index i k)) (hm.lift k)
      hc (fun p => chunk_len (he p.1) p.2.isLt)
    exact (R.flat (f := fun a j => (r a j).1) hk hr.1).congr
      (fun a => (table_flat ..).symm)
  · let K := fun p : Realizes.Row m => k p.1
    let v (a : α) (j : Fin (m a)) := (u a).2[j.val]'(j.isLt.trans_eq (hu a).symm)
    let g (a : Realizes.Row m) (j : Fin (K a)) :=
      (r a.1 j).2[a.2.val]'(a.2.isLt.trans_eq (hru a.1 j).symm)
    have hC := pt_chunk (k := fun p : Realizes.Row K => k p.1.1)
      (((pt_L ht hm).lift m).lift K) (N.index (rowIn i m) K) ((hx.lift m).lift K)
      (fun p => he p.1.1) (fun p => p.2.isLt)
    have hR := pt_row hM ((ht.lift m).lift K) ((hn.lift m).lift K)
      (((hb.lift m).lift K).add (N.index (rowIn i m) K)) ((hm.lift m).lift K)
      hC (fun p => chunk_len (he p.1.1) p.2.isLt)
    have hbits : R (rowIn (rowIn i m) K) (fun p => [g p.1 p.2]) :=
      hR.2.bit ((N.index i m).lift K)
        (fun p => p.1.2.isLt.trans_eq (hru p.1.1 p.2).symm)
    have hpar := (R.ofFn (f := g) (hk.lift m) hbits).run parity_pt
    have hv : R (rowIn i m) (fun p => [v p.1 p.2]) := by
      apply hpar.congr
      intro p
      rw [List.ofFn_eq_map]
      exact congrArg (fun z => [z]) (table_bit _ _ _ _ _ _ (he p.1) p.2).symm
    apply (R.ofFn (f := v) hm hv).congr
    intro a
    apply List.ext_getElem
    · exact List.length_ofFn.trans (hu a).symm
    · intros
      rw [List.getElem_ofFn]

theorem pt_outer (hM : PolyTimeComputable M) (ht : N i t) (hn : N i n)
    (hm : N i m) (hk : N i k) (hx : R i x) (he : ∀ a, (x a).length = k a * L (t a) (m a)) :
    R i (fun a => outer (t a) (m a) (k a) (calls M (n a)) (x a)) := by
  obtain ⟨hr,hs⟩ := pt_table hM ht hn (N.const i 0) hm hk hx he
  exact hr.append hs

end
end HILL.PRG.Advice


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

namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
noncomputable section
open Realizes
variable {α : Type} {i x y : α → Bits} {n t m k b : α → ℕ} {M : Bits → Bits}

theorem pt_wrap (hM : PolyTimeComputable M) (ht : N i t) (hn : N i n)
    (hm : N i m) {p q j : α → ℕ} (hp : N i p) (hq : N i q) (hj : N i j)
    {a b u v : α → Bits}
    (ha : R i a) (hb : R i b) (hu : R i u) (hv : R i v) (hy : R i y) (hx : R i x)
    (hbl : ∀ z, (b z).length = j z) (hjm : ∀ z, j z < m z)
    (hxl : ∀ z, (x z).length = L (t z) (m z-(j z+1)))
    (hul : ∀ z, (u z).length = p z * L (t z) (m z))
    (hvl : ∀ z, (v z).length = q z * L (t z) (m z)) :
    R i (fun z => wrap (t z) (m z) (p z) (q z) (calls M (n z)) (u z) (v z)
      (sp (t z) (m z) (j z) (calls M (n z) (p z)) (y z) (a z) (b z) (x z))) := by
  obtain ⟨h1,h2⟩ := pt_table hM ht hn (N.const i 0) hm hp hu hul
  obtain ⟨h3,h4⟩ := pt_table hM ht hn (hp.add (N.const i 1)) hm hq hv hvl
  obtain ⟨h5,h6⟩ := pt_row hM ht hn hp (hm.sub (hj.add (N.const i 1))) hx hxl
  have hy' := pt_cut ((N.const i 1).add ht) hy
  have htx (z) := (next_lengths (hxl z)).1
  have ht' : ∀ z, t z ≤ (x z).length := by
    intro z
    rw [hxl,L,Nat.succ_mul]
    omega
  have hu' := pt_xor (hy'.drop (N.const i 1)) (hx.take ht ht') ht (by simp) htx
  have hab := ha.append (hu'.append h5)
  have hbb := hb.append ((hy'.take (N.const i 1) (by simp)).append h6)
  have hh := pt_xor hbb h4 hm (by
    intro z
    have := hjm z
    have he := (row_valid _ (calls M (n z) (p z)) _ _ (hxl z)).2
    simp only [List.length_append, hbl, List.length_take, cut_len, he]
    omega) (fun z => (table_len _ _ _ _ _ _ (hvl z)).2)
  have hout := pt_xor h2 hh hm
    (fun z => (table_len _ _ _ _ _ _ (hul z)).2)
    (fun z => xl (by
      have := hjm z
      have he := (row_valid _ (calls M (n z) (p z)) _ _ (hxl z)).2
      simp only [List.length_append, hbl, List.length_take, cut_len, he]
      omega) (table_len _ _ _ _ _ _ (hvl z)).2)
  exact (h1.append (hab.append h3)).append hout

theorem pt_unpair {p q : α → ℕ} (hx : R i x)
    (he : ∀ a, (x a).length = Nat.pair (p a) (q a)) : N i p ∧ N i q := by
  have hd : R i (fun a => enc (p a) (enc (q a) [])) :=
    (hx.run UnpairMachine.decodeWord_polytime).congr
      (fun a => UnpairMachine.decodeWord_of_length_pair _ _ _ (he a))
  exact ⟨hd.first,hd.rest.first⟩

end
end HILL.PRG.Advice


namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
noncomputable section
open Realizes
variable {α : Type} {i x y : α → Bits} {n t m k b : α → ℕ} {M : Bits → Bits}

structure Input (G : FunEns) (m p q j c : ℕ → ℕ) where
  n : ℕ
  y : Bits
  a : Bits
  b : Bits
  x : Bits
  u : Bits
  v : Bits
  r : Bits
  w : Bits
  hy : y.length = G.ℓ n
  ha : a.length = j n * G.t n
  hb : b.length = j n
  hx : x.length = L (G.t n) (m n-(j n+1))
  hu : u.length = p n * L (G.t n) (m n)
  hv : v.length = q n * L (G.t n) (m n)
  hr : r.length = c n
  hw : w.length = spare (G.t n) (m n) (p n) (q n) (j n) (c n)

theorem sim_pt (G : FunEns) (m p k j c : ℕ → ℕ) (hM : PolyTimeComputable M)
    (ht : PTimeParam G.t) (hl : PTimeParam G.ℓ)
    (hm : PTimeParam m) (hk : PTimeParam k) (hj : ∀ s, j s < m s)
    (A : Adv) :
    let q := fun s => k s - (p s + 1)
    let α := Input G m p q j c
    R (fun z : α => encAdvice z.n (p z.n)
        (z.y ++ (z.a ++ (z.b ++ (z.x ++ (z.u ++ (z.v ++ (z.r ++ z.w))))))))
      (fun z => A.run (encAdvice z.n 0
        (wrap (G.t z.n) (m z.n) (p z.n) (q z.n) (calls M z.n) z.u z.v
         (sp (G.t z.n) (m z.n) (j z.n) (calls M z.n (p z.n)) z.y z.a z.b z.x) ++ z.r))) := by
  intro q β
  let I (z : β) := encAdvice z.n (p z.n)
        (z.y ++ (z.a ++ (z.b ++ (z.x ++ (z.u ++ (z.v ++ (z.r ++ z.w)))))))
  have hi : R I (fun z => enc z.n (enc (p z.n)
        (z.y ++ (z.a ++ (z.b ++ (z.x ++ (z.u ++ (z.v ++ (z.r ++ z.w))))))))) := R.input I
  have hn := hi.first
  have hp := hi.rest.first
  have ht' := pt_param ht hn
  have hm' := pt_param hm hn
  have hq := (pt_param hk hn).sub (hp.add (N.const I 1))
  obtain ⟨hy,htape⟩ := hi.rest.rest.split (pt_param hl hn) Input.hy
  let raw' := fun z : β => raw (G.t z.n) (m z.n) (p z.n) (q z.n) (j z.n) (c z.n)
  have hlen (z : β) :
      (z.a ++ (z.b ++ (z.x ++ (z.u ++ (z.v ++ (z.r ++ z.w)))))).length =
      Nat.pair (j z.n) (raw' z) := by
    simp only [List.length_append,z.ha,z.hb,z.hx,z.hu,z.hv,z.hr,z.hw]
    exact (tape_eq ..).symm
  obtain ⟨hj',hraw⟩ := pt_unpair (p := fun z => j z.n) (q := raw') htape hlen
  obtain ⟨ha,s1⟩ := htape.split (hj'.mul ht') Input.ha
  obtain ⟨hb,s2⟩ := s1.split hj' Input.hb
  have hxl := pt_L ht' (hm'.sub (hj'.add (N.const I 1)))
  obtain ⟨hx,s3⟩ := s2.split hxl Input.hx
  have hul := hp.mul (pt_L ht' hm')
  have hvl := hq.mul (pt_L ht' hm')
  obtain ⟨hu,s4⟩ := s3.split hul Input.hu
  obtain ⟨hv,s5⟩ := s4.split hvl Input.hv
  have hc : N I (fun z => c z.n) :=
    (((((hraw.sub (hj'.mul ht')).sub hj').sub hxl).sub hul).sub hvl).congr
      (by intro z; unfold raw' raw q; simp only [Nat.add_sub_cancel_left])
  have hr := (s5.split hc Input.hr).1
  have hw := pt_wrap hM ht' hn hm' hp hq hj' ha hb hu hv hy hx
    Input.hb (fun z => hj z.n) Input.hx Input.hu Input.hv
  exact (hn.encA (N.const I 0) (hw.append hr)).run A.polyTime

theorem simulator (G : FunEns) (p m k : ℕ → ℕ) (hM : PolyTimeComputable M)
    (ht : PTimeParam G.t) (hl : PTimeParam G.ℓ)
    (hm : PTimeParam m) (hk : PTimeParam k) (hp : IsPoly p) : Simulators G p m k M := by
  intro A j hj
  let q := fun s => k s - (p s + 1)
  obtain ⟨run,hrun,h⟩ := sim_pt G m p k j A.coins hM ht hl hm hk hj A
  have hq : IsPoly q := isPoly_of_le (fun _ => Nat.sub_le _ _) (ispoly_of_param _ hk)
  have hj' : IsPoly j := isPoly_of_le (fun s => (hj s).le) (ispoly_of_param _ hm)
  let B : Adv := ⟨run, hrun, _, p_tape (ispoly_of_param _ ht) (ispoly_of_param _ hm)
    hp hq hj' A.coinsPoly⟩
  refine ⟨B, fun s y hy => ⟨rfl, ?_⟩⟩
  intro a b x u v r w ha hb hx hu hv hr hw
  exact h ⟨s,y,a,b,x,u,v,r,w,hy,ha,hb,hx,hu,hv,hr,hw⟩

end
end HILL.PRG.Advice


namespace HILL.PRG

open MachineContracts CLRS.Chapter34.Turing.PolyBuilder Turing.TM2Comp

private theorem polynomialParameterArithmetic {p q : ℕ → ℕ}
    (hp : PolyParam (fun n => (p n : ℝ))) (hq : PolyParam (fun n => (q n : ℝ))) :
    PolyParam (fun n => ((p n + q n : ℕ) : ℝ)) ∧
      PolyParam (fun n => ((p n * q n : ℕ) : ℝ)) := by
  obtain ⟨a, ha, hp⟩ := hp
  obtain ⟨b, hb, hq⟩ := hq
  let c := a + b + a * b
  have hc : 0 < c := by dsimp [c]; omega
  have bounds (n : ℕ) (hn : 1 ≤ n) :
      1 / ((c : ℝ) * (n : ℝ) ^ c) ≤ 1 ∧
      1 ≤ (p n : ℝ) ∧ 1 ≤ (q n : ℝ) ∧
      (p n : ℝ) + q n ≤ (c : ℝ) * (n : ℝ) ^ c ∧
      (p n : ℝ) * q n ≤ (c : ℝ) * (n : ℝ) ^ c := by
    have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hD : (1 : ℝ) ≤ (c : ℝ) * (n : ℝ) ^ c :=
      one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hc) (one_le_pow₀ hnR)
    have hp1 : (1 : ℝ) ≤ p n := by
      have h : (0 : ℝ) < p n := (one_div_pos.mpr (by positivity)).trans_le (hp n hn).1
      exact Nat.one_le_cast.mpr (Nat.cast_pos.mp h)
    have hq1 : (1 : ℝ) ≤ q n := by
      have h : (0 : ℝ) < q n := (one_div_pos.mpr (by positivity)).trans_le (hq n hn).1
      exact Nat.one_le_cast.mpr (Nat.cast_pos.mp h)
    refine ⟨div_le_one_of_le₀ hD (zero_le_one.trans hD), hp1, hq1, ?_, ?_⟩
    · have h₁ : (n : ℝ) ^ a ≤ (n : ℝ) ^ c :=
        pow_le_pow_right₀ hnR (by dsimp [c]; omega)
      have h₂ : (n : ℝ) ^ b ≤ (n : ℝ) ^ c :=
        pow_le_pow_right₀ hnR (by dsimp [c]; omega)
      calc
        _ ≤ (a : ℝ) * (n : ℝ) ^ a + (b : ℝ) * (n : ℝ) ^ b :=
          add_le_add (hp n hn).2 (hq n hn).2
        _ ≤ (a : ℝ) * (n : ℝ) ^ c + (b : ℝ) * (n : ℝ) ^ c :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
            (mul_le_mul_of_nonneg_left h₂ (by positivity))
        _ ≤ _ := by
          rw [← add_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          dsimp [c]
          push_cast
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) b)]
    · calc
        _ ≤ ((a : ℝ) * (n : ℝ) ^ a) * ((b : ℝ) * (n : ℝ) ^ b) :=
          mul_le_mul (hp n hn).2 (hq n hn).2 (by positivity) (by positivity)
        _ = ((a * b : ℕ) : ℝ) * (n : ℝ) ^ (a + b) := by rw [pow_add]; push_cast; ring
        _ ≤ _ := mul_le_mul
          (Nat.cast_le.mpr (by dsimp [c]; omega))
          (pow_le_pow_right₀ hnR (by dsimp [c]; omega)) (by positivity) (by positivity)
  constructor
  · refine ⟨c, hc, fun n hn => ?_⟩
    obtain ⟨hd, hpn, hqn, hSum, _⟩ := bounds n hn
    push_cast
    exact ⟨hd.trans (by linarith), hSum⟩
  · refine ⟨c, hc, fun n hn => ?_⟩
    obtain ⟨hd, hpn, hqn, _, hProd⟩ := bounds n hn
    push_cast
    exact ⟨hd.trans (one_le_mul_of_one_le_of_one_le hpn hqn), hProd⟩
/-- Addition and multiplication of length parameters have uniform TM2 certificates. -/
theorem parameterArithmetic : ∀ p q : ℕ → ℕ, PTimeParam p → PTimeParam q →
    PTimeParam (fun n => p n + q n) ∧ PTimeParam (fun n => p n * q n) := by
  intro p q hp hq
  have hPoly := polynomialParameterArithmetic hp.1 hq.1
  obtain ⟨P⟩ := hp.2
  obtain ⟨Q⟩ := hq.2
  let left := Classical.choice (TM2ComputableInPolyTime.comp_scratch P
    (boundedLoop_computableInPolyTime (tagBody .tick)))
  let right := Classical.choice (TM2ComputableInPolyTime.comp_scratch Q
    (boundedLoop_computableInPolyTime (tagBody .separator)))
  let both := unaryFrameSameInputConcat_computableInPolyTime left right
  have hAdd := TM2ComputableInPolyTime.comp_scratch both
    (boundedLoop_computableInPolyTime addBody)
  have hMul := TM2ComputableInPolyTime.comp_scratch both
    (nestedLoop_computableInPolyTime mulBody)
  refine ⟨⟨hPoly.1, ?_⟩, ⟨hPoly.2, ?_⟩⟩
  · simpa only [Levin2003.PolyTimeComputable, Function.comp_def, tagBody, List.flatMap_replicate,
      List.flatten_replicate_singleton, addBody_runs] using hAdd
  · simpa only [Levin2003.PolyTimeComputable, Function.comp_def, tagBody, List.flatMap_replicate,
      List.flatten_replicate_singleton, mulBody_runs] using hMul

end HILL.PRG

namespace HILL.PRG.Advice
open HybridTape
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
noncomputable section
open Realizes
variable {α : Type} {i x y : α → Bits} {n t m k b : α → ℕ} {M : Bits → Bits}

theorem pt_one : PTimeParam (fun _ => 1) := by
  refine ⟨⟨1,by decide,fun n hn => ?_⟩, polytime_constWord _⟩
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [Nat.cast_one, pow_one, one_mul]
  exact ⟨div_le_one_of_le₀ h (by positivity),h⟩

theorem pt_succ (c : ℕ) : PTimeParam (fun _ => c + 1) := by
  induction c with
  | zero => exact pt_one
  | succ c ih => exact (parameterArithmetic _ _ ih pt_one).1

theorem pt_id : PTimeParam (fun n => n) := by
  refine ⟨⟨1,by decide,fun n hn => ?_⟩, ?_⟩
  · have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Nat.cast_one,pow_one,one_mul]
    exact ⟨(div_le_one_of_le₀ h (by positivity)).trans h,le_rfl⟩
  · simpa using polytime_unary_product polytime_idWord (polytime_constWord [true])

theorem pt_pow (c : ℕ) : PTimeParam (fun n => n^c) := by
  induction c with
  | zero => simpa using pt_one
  | succ c ih => simpa only [pow_succ] using (parameterArithmetic _ _ ih pt_id).2

theorem params {p : ℕ → ℕ} (hp : IsPoly p) :
    ∃ k, PTimeParam k ∧ ∀ s, p s < k s := by
  obtain ⟨c,h⟩ := hp
  refine ⟨fun n => (c+1)*n^c + (c+1),
    (parameterArithmetic _ _ (parameterArithmetic _ _ (pt_succ c) (pt_pow c)).2 (pt_succ c)).1,
    fun s => ?_⟩
  have hh := h s
  simp only [Nat.add_mul,one_mul]
  omega

theorem pt_gen {t m k : ℕ → ℕ} (ht : PTimeParam t) (hm : PTimeParam m)
    (hk : PTimeParam k) (hM : PolyTimeComputable M) : (gen t m k M).PTime Z := by
  let s := fun n => k n * L (t n) (m n)
  have hs : PTimeParam s := (parameterArithmetic _ _ hk
    (parameterArithmetic _ _ (parameterArithmetic _ _ hm pt_one).1 ht).2).2
  have hl := (parameterArithmetic _ _
    (parameterArithmetic _ _ hk (parameterArithmetic _ _ hm ht).2).2 hm).1
  let β := Σ n : ℕ, {x : Bits // x ∈ cube (s n)}
  let I := fun z : β => encAdvice z.1 0 z.2.val
  have hi : R I (fun z => enc z.1 (enc 0 z.2.val)) := R.input I
  have hn := hi.first
  obtain ⟨Q,hQ,he⟩ := pt_outer hM (pt_param ht hn) hn (pt_param hm hn)
    (pt_param hk hn) hi.rest.rest (fun z => mem_cube_iff_length.mp z.2.property)
  exact ⟨hs,hl,⟨0,by simp [Z]⟩,Q,hQ,fun n x hx =>
    ⟨he ⟨n,x,hx⟩, outer_len _ _ _ _ _ (mem_cube_iff_length.mp hx)⟩⟩

end
end HILL.PRG.Advice

open HILL.PRG HILL.PRG.Advice

theorem solution (G : FunEns) (a : ℕ → ℕ) (hG : IsPRG G a) :
    ∃ G' : FunEns, IsPRG G' (fun _ => 0) := by
  obtain ⟨ht,hl,ha,M,hM,he⟩ := hG.1
  obtain ⟨k,hk,hgt⟩ := params ha
  let m := fun n => k n * G.t n + 1
  have hm : PTimeParam m := (parameterArithmetic _ _
    (parameterArithmetic _ _ hk ht).2 pt_one).1
  refine ⟨gen G.t m k M, pt_gen ht hm hk hM, ?_,
    secure G a m k M hG (ispoly_of_param _ hm) (fun n => Nat.succ_pos _) hgt he
      (simulator G a m k hM ht hl hm hk ha)⟩
  intro n _
  simp only [gen,L,m]
  nlinarith
