-- Prove2me | solution 1 for PvsNP.initialized_tape_run_eq_shadow_run
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:20:12.704617+00:00
-- url     : https://prove2.me/submissions/a5d43185-1506-4e27-b2f0-3664ecc303ab

import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Function.Basic

set_option autoImplicit false

theorem solution {State Cell Symbol : Type*}
    [DecidableEq Cell] (initial : Cell → Symbol)
    (driver : State → Cell → Symbol → State × Cell × Option Symbol)
    (control : State) (origin : Cell) (ticks : ℕ) :
    let materialize : State × Cell × (Cell → Option Symbol) → State × Cell × (Cell → Symbol) :=
      fun (q, head, stored) => (q, head, fun i => (stored i).getD (initial i))
    let native : State × Cell × (Cell → Symbol) → State × Cell × (Cell → Symbol) :=
      fun (q, head, tape) =>
        let (next, target, write) := driver q head (tape head)
        (next, target, write.elim tape fun value => Function.update tape head value)
    let shadow : State × Cell × (Cell → Option Symbol) → State × Cell × (Cell → Option Symbol) :=
      fun (q, head, stored) =>
        let (next, target, write) := driver q head ((stored head).getD (initial head))
        (next, target, write.elim stored fun value => Function.update stored head (some value))
    materialize (shadow^[ticks] (control, origin, fun _ => none)) =
      native^[ticks] (control, origin, initial) := by
  dsimp only
  let reveal (stored : Cell → Option Symbol) : Cell → Symbol :=
    fun i => (stored i).getD (initial i)
  let materialize : State × Cell × (Cell → Option Symbol) → State × Cell × (Cell → Symbol) :=
    fun (q, head, stored) => (q, head, reveal stored)
  let native : State × Cell × (Cell → Symbol) → State × Cell × (Cell → Symbol) :=
    fun (q, head, tape) =>
      let (next, target, write) := driver q head (tape head)
      (next, target, write.elim tape fun value => Function.update tape head value)
  let shadow : State × Cell × (Cell → Option Symbol) → State × Cell × (Cell → Option Symbol) :=
    fun (q, head, stored) =>
      let (next, target, write) := driver q head (reveal stored head)
      (next, target, write.elim stored fun value => Function.update stored head (some value))
  change materialize (shadow^[ticks] (control, origin, fun _ => none)) =
    native^[ticks] (control, origin, initial)
  have overwrite (stored : Cell → Option Symbol) (head : Cell) (value : Symbol) :
      reveal (Function.update stored head (some value)) = Function.update (reveal stored) head value := by
    funext i
    by_cases atHead : i = head
    · subst i
      simp [reveal]
    · simp [reveal, Function.update_of_ne atHead]
  have step (cfg : State × Cell × (Cell → Option Symbol)) :
      materialize (shadow cfg) = native (materialize cfg) := by
    obtain ⟨q, head, stored⟩ := cfg
    rcases action : driver q head (reveal stored head) with ⟨next, target, write⟩
    cases write <;> simp [materialize, shadow, native, action, overwrite]
  induction ticks with
  | zero => rfl
  | succ ticks ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ih]
