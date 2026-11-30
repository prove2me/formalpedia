-- Prove2me | solution 1 for RSGRecognition.framedVerifierInput_polytime
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T19:19:27.031743+00:00
-- url     : https://prove2.me/submissions/05ec08f8-1939-4359-b382-76d496249d43

import Definitions.hex_7d.hex_98.Def_rsg_recognition_core
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace RSGRecognition.ThreeSATHardness

open StateTransition (EvalsToInTime)
open RSGRecognition

private abbrev taggedPairEncoding : Word × Word → List (Bool ⊕ Bool) :=
  (Computability.encodingProd
    (Computability.encodingList Bool) (Computability.encodingList Bool)).encode

private def framePair (pair : Word × Word) : Word :=
  frame pair.1 ++ pair.2

private def oneStep {α : Type} {step : α → Option α} (source target : α)
    (transition : step source = some target) :
    EvalsToInTime step source (some target) 1 where
  steps := 1
  evals_in_steps := transition
  steps_le_m := le_rfl

private def rebound {α : Type} {step : α → Option α}
    {source : α} {target : Option α} {oldBudget newBudget : ℕ}
    (trace : EvalsToInTime step source target oldBudget)
    (budget : oldBudget ≤ newBudget) :
    EvalsToInTime step source target newBudget where
  steps := trace.steps
  evals_in_steps := trace.evals_in_steps
  steps_le_m := trace.steps_le_m.trans budget

private abbrev Tagged := Bool ⊕ Bool

private abbrev alphabet : Fin 4 → Type :=
  Fin.cases Tagged (fun _ => Bool)

private abbrev Statement := Turing.TM2.Stmt alphabet (Fin 3) (Option Tagged)

private def next (phase : Fin 3) : Statement :=
  .load (fun _ => none) (.goto (fun _ => phase))

private def payload (symbol : Tagged) : Bool := Sum.elim id id symbol

private def scanStatement : Statement :=
  .pop 0 (fun _ symbol => symbol) <|
    .branch Option.isSome
      (.push 1 (fun state => payload (state.getD (.inr false))) <|
        .branch (fun state => (state.bind Sum.getLeft?).isSome)
          (.push 2 (fun _ => true) (next 0)) (next 0))
      (next 1)

private def restoreStatement : Statement :=
  .pop 1 (fun _ bit => bit.map Sum.inr) <|
    .branch Option.isSome
      (.push 3 (fun state => payload (state.getD (.inr false))) (next 1))
      (.push 3 (fun _ => false) (next 2))

private def prefixStatement : Statement :=
  .pop 2 (fun _ bit => bit.map Sum.inr) <|
    .branch Option.isSome
      (.push 3 (fun _ => true) (next 2))
      .halt

private abbrev framer : Turing.FinTM2 where
  K := Fin 4
  k₀ := 0
  k₁ := 3
  Γ := alphabet
  Λ := Fin 3
  main := 0
  σ := Option Tagged
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Tagged)
  m phase :=
    if phase = 0 then scanStatement
    else if phase = 1 then restoreStatement
    else prefixStatement

private def framerStacks (input : List Tagged) (buffer ticks output : Word) :
    (stack : Fin 4) → List (alphabet stack) :=
  Fin.cases (motive := fun stack => List (alphabet stack))
    input (fun stack => ![buffer, ticks, output] stack)

@[simp] private theorem stacks_input (input : List Tagged) (buffer ticks output : Word) :
    framerStacks input buffer ticks output 0 = input := rfl

@[simp] private theorem stacks_buffer (input : List Tagged) (buffer ticks output : Word) :
    framerStacks input buffer ticks output 1 = buffer := rfl

@[simp] private theorem stacks_ticks (input : List Tagged) (buffer ticks output : Word) :
    framerStacks input buffer ticks output 2 = ticks := rfl

@[simp] private theorem stacks_output (input : List Tagged) (buffer ticks output : Word) :
    framerStacks input buffer ticks output 3 = output := rfl

private def config (phase : Fin 3) (input : List Tagged) (buffer ticks output : Word) :
    framer.Cfg where
  l := some phase
  var := none
  stk := framerStacks input buffer ticks output

private theorem framer_init (input : List Tagged) :
    Turing.initList framer input = config 0 input [] [] [] := by
  simp only [framer, Turing.initList, config]
  congr 1
  funext stack
  fin_cases stack <;> rfl

private def countMarkers (input : List Tagged) : Word :=
  List.replicate (input.filterMap Sum.getLeft?).length true

@[simp] private theorem countMarkers_nil : countMarkers [] = [] := rfl

private theorem countMarkers_inl (bit : Bool) (input : List Tagged) :
    countMarkers (.inl bit :: input) = countMarkers input ++ [true] := by
  change List.replicate ((input.filterMap Sum.getLeft?).length + 1) true = _
  rw [List.replicate_succ', countMarkers]

private theorem countMarkers_inr (bit : Bool) (input : List Tagged) :
    countMarkers (.inr bit :: input) = countMarkers input := rfl

private theorem scan_step (symbol : Tagged) (input : List Tagged)
    (buffer ticks output : Word) :
    framer.step (config 0 (symbol :: input) buffer ticks output) =
      some (config 0 input (payload symbol :: buffer) (countMarkers [symbol] ++ ticks) output) := by
  cases symbol <;> rename_i bit <;> cases bit
  all_goals
    simp only [countMarkers] <;>
      simp [framer, config, scanStatement, restoreStatement, prefixStatement,
        next, payload, Turing.haltList, Turing.FinTM2.step, Turing.TM2.step,
        Turing.TM2.stepAux] <;>
        try dsimp [List.head?, List.tail, Option.isSome, Option.getD, Option.map] <;>
        apply congrArg some <;> congr 1 <;> funext stack <;> fin_cases stack <;>
        first | rfl | simp [Function.update, framerStacks]

private theorem scan_finish (buffer ticks output : Word) :
    framer.step (config 0 [] buffer ticks output) = some (config 1 [] buffer ticks output) := by
  simp [framer, config, scanStatement, restoreStatement, prefixStatement,
    next, payload, Turing.haltList, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux] <;>
    try dsimp [List.head?, List.tail, Option.isSome, Option.getD, Option.map] <;>
    apply congrArg some <;> congr 1 <;> funext stack <;> fin_cases stack <;>
    first | rfl | simp [Function.update, framerStacks]

private theorem restore_step (bit : Bool) (buffer ticks output : Word) :
    framer.step (config 1 [] (bit :: buffer) ticks output) =
      some (config 1 [] buffer ticks (bit :: output)) := by
  cases bit
  all_goals
    simp [framer, config, scanStatement, restoreStatement, prefixStatement,
      next, payload, Turing.haltList, Turing.FinTM2.step, Turing.TM2.step,
      Turing.TM2.stepAux] <;>
      try dsimp [List.head?, List.tail, Option.isSome, Option.getD, Option.map] <;>
      apply congrArg some <;> congr 1 <;> funext stack <;> fin_cases stack <;>
      first | rfl | simp [Function.update, framerStacks]

private theorem restore_finish (ticks output : Word) :
    framer.step (config 1 [] [] ticks output) = some (config 2 [] [] ticks (false :: output)) := by
  simp [framer, config, scanStatement, restoreStatement, prefixStatement,
    next, payload, Turing.haltList, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux] <;>
    try dsimp [List.head?, List.tail, Option.isSome, Option.getD, Option.map] <;>
    apply congrArg some <;> congr 1 <;> funext stack <;> fin_cases stack <;>
    first | rfl | simp [Function.update, framerStacks]

private theorem prefix_step (bit : Bool) (ticks output : Word) :
    framer.step (config 2 [] [] (bit :: ticks) output) =
      some (config 2 [] [] ticks (true :: output)) := by
  cases bit
  all_goals
    simp [framer, config, scanStatement, restoreStatement, prefixStatement,
      next, payload, Turing.haltList, Turing.FinTM2.step, Turing.TM2.step,
      Turing.TM2.stepAux] <;>
      try dsimp [List.head?, List.tail, Option.isSome, Option.getD, Option.map] <;>
      apply congrArg some <;> congr 1 <;> funext stack <;> fin_cases stack <;>
      first | rfl | simp [Function.update, framerStacks]

private theorem prefix_finish (output : Word) :
    framer.step (config 2 [] [] [] output) = some (Turing.haltList framer output) := by
  simp [framer, config, scanStatement, restoreStatement, prefixStatement,
    next, payload, Turing.haltList, Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux] <;>
    try dsimp [List.head?, List.tail, Option.isSome, Option.getD, Option.map] <;>
    apply congrArg some <;> congr 1 <;> funext stack <;> fin_cases stack <;>
    first | rfl | simp [Function.update, framerStacks]

private def scanTrace (input : List Tagged) (buffer ticks output : Word) :
    EvalsToInTime framer.step (config 0 input buffer ticks output)
      (some (config 1 [] ((input.map payload).reverse ++ buffer)
        (countMarkers input ++ ticks) output)) (input.length + 1) := by
  induction input generalizing buffer ticks with
  | nil => simpa [countMarkers] using oneStep _ _ (scan_finish buffer ticks output)
  | cons symbol input ih =>
      have first := oneStep _ _ (scan_step symbol input buffer ticks output)
      have rest := ih (payload symbol :: buffer) (countMarkers [symbol] ++ ticks)
      have both := EvalsToInTime.trans framer.step _ _ _ _ _ first rest
      cases symbol <;>
        simpa [countMarkers_inl, countMarkers_inr, List.reverse_cons, List.append_assoc,
          Nat.add_assoc] using both

private def restoreTrace (buffer ticks output : Word) :
    EvalsToInTime framer.step (config 1 [] buffer ticks output)
      (some (config 2 [] [] ticks (false :: (buffer.reverse ++ output)))) (buffer.length + 1) := by
  induction buffer generalizing output with
  | nil => simpa using oneStep _ _ (restore_finish ticks output)
  | cons bit buffer ih =>
      have first := oneStep _ _ (restore_step bit buffer ticks output)
      have rest := ih (bit :: output)
      have both := EvalsToInTime.trans framer.step _ _ _ _ _ first rest
      simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc] using both

private def prefixTrace (ticks output : Word) :
    EvalsToInTime framer.step (config 2 [] [] ticks output)
      (some (Turing.haltList framer (List.replicate ticks.length true ++ output)))
      (ticks.length + 1) := by
  induction ticks generalizing output with
  | nil => simpa using oneStep _ _ (prefix_finish output)
  | cons bit ticks ih =>
      have first := oneStep _ _ (prefix_step bit ticks output)
      have rest := ih (true :: output)
      have both := EvalsToInTime.trans framer.step _ _ _ _ _ first rest
      simpa [List.replicate_succ', List.append_assoc, Nat.add_assoc] using both

private def totalTrace (pair : Word × Word) :
    EvalsToInTime framer.step (Turing.initList framer (taggedPairEncoding pair))
      (some (Turing.haltList framer (framePair pair)))
      (3 * (taggedPairEncoding pair).length + 3) := by
  let input := taggedPairEncoding pair
  have content : input.map payload = pair.1 ++ pair.2 := by
    simp [input, taggedPairEncoding, Computability.encodingProd, Computability.encodingList,
      List.map_map, Function.comp_def, payload]
  have markers : countMarkers input = List.replicate pair.1.length true := by
    have leftOnly : input.filterMap Sum.getLeft? = pair.1 := by
      change (pair.1.map Sum.inl ++ pair.2.map Sum.inr : List Tagged).filterMap Sum.getLeft? = _
      simp only [List.filterMap_append, List.filterMap_map]
      change pair.1.filterMap some ++ pair.2.filterMap (fun _ => none) = _
      simp
    simp only [countMarkers, leftOnly]
  have inputLength : input.length = pair.1.length + pair.2.length := by
    simp [input, taggedPairEncoding, Computability.encodingProd, Computability.encodingList]
  have first := scanTrace input [] [] []
  simp only [List.append_nil] at first
  have second := restoreTrace (input.map payload).reverse (countMarkers input) []
  simp only [List.reverse_reverse, List.append_nil] at second
  have third := prefixTrace (countMarkers input) (false :: input.map payload)
  have firstTwo := EvalsToInTime.trans framer.step _ _ _ _ _ first second
  have allSteps := EvalsToInTime.trans framer.step _ _ _ _ _ firstTwo third
  rw [framer_init]
  have bounded := rebound (newBudget := 3 * input.length + 3) allSteps (by
    simp only [markers, List.length_replicate, List.length_reverse, List.length_map, inputLength]
    omega)
  simpa [markers, content, framePair, frame, List.append_assoc] using bounded

/-- The certificate framing operation is linear time on the TM2 stack machine. -/
theorem framePair_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime taggedPairEncoding wordEncoding.encode framePair) := by
  refine ⟨{
    tm := framer
    inputAlphabet := Equiv.refl Tagged
    outputAlphabet := Equiv.refl Bool
    time := 3 * Polynomial.X + 3
    outputsFun := ?_
  }⟩
  intro pair
  let yields (input : List Tagged) (output : Word) :=
    EvalsToInTime framer.step (Turing.initList framer input)
      (some (Turing.haltList framer output))
      ((3 * Polynomial.X + 3 : Polynomial ℕ).eval (taggedPairEncoding pair).length)
  change yields ((taggedPairEncoding pair).map id) ((framePair pair).map id)
  rw [List.map_id, List.map_id]
  simpa [yields] using totalTrace pair

end RSGRecognition.ThreeSATHardness

theorem solution :
    Nonempty (Turing.TM2ComputableInPolyTime
      (Computability.encodingProd
        (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
      RSGRecognition.wordEncoding.encode
      (fun pair : RSGRecognition.Word × RSGRecognition.Word =>
        RSGRecognition.frame pair.1 ++ pair.2)) :=
  RSGRecognition.ThreeSATHardness.framePair_polytime
