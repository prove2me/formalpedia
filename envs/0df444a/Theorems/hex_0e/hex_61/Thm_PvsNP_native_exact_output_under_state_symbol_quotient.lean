-- Prove2me | Theorems.hex_0e.hex_61.Thm_PvsNP_native_exact_output_under_state_symbol_quotient
-- name    : PvsNP.native_exact_output_under_state_symbol_quotient
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:55:26.051991+00:00
-- url     : https://prove2.me/theorems/0e61dc02-d741-5e6a-8aa7-25a7cc99526f
-- title:
--   An exact native state and work-symbol quotient preserves the verdict
-- statement:
--   Consider two native machines, a map of live states and a blank-preserving map of work symbols. On a closed invariant containing the initial concrete configuration, suppose their first-match transitions agree after projection, ignoring extra work-tape actions and interpreting missing work actions as no-ops. Then the machines emit the same literal output and have equal halt flags at every clock.
-- source:
--   Exact write-before-move native tape semantics and first-match transition table.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

theorem PvsNP.native_exact_output_under_state_symbol_quotient (control symbol : ℕ → ℕ)
    (d quotient : Turing.MultiTapeTM.Universal.Desc) (input : List ℕ)
    (safe : Turing.MultiTapeTM.Universal.SCfg → Prop)
    (tapes : quotient.tapes = d.tapes) (initial : quotient.q₀ = control d.q₀)
    (start : safe (Turing.MultiTapeTM.Universal.init d))
    (closed : ∀ c, safe c → safe (Turing.MultiTapeTM.Universal.step d input c).1)
    (time : ℕ) :
    let get := fun (m : Turing.MultiTapeTM.Universal.Desc) (key : Turing.MultiTapeTM.Universal.Key) =>
      ((m.table.find? (fun row => decide (row.1 = key))).map Prod.snd).getD
        ⟨.zero, [], none, none⟩
    let pad := fun (n : ℕ) (actions : List (Option (Option ℕ) × SignType)) =>
      actions.take n ++ List.replicate (n - actions.length) (none, .zero)
    (∀ c, safe c → ∀ q, c.state = some q →
      let read := Turing.MultiTapeTM.Universal.inputSymbol input c.inputPos
      let old := c.workTapes.map Turing.MultiTapeTM.Universal.Tape.read
      let a := get d ⟨q, read, old⟩
      let b := get quotient ⟨control q, read, old.map (Option.map symbol)⟩
      a.inputTape = b.inputTape ∧ a.output = b.output ∧ a.state.map control = b.state ∧
        pad c.workTapes.length (a.workTapes.map (fun entry => (entry.1.map (Option.map symbol), entry.2))) =
          pad c.workTapes.length b.workTapes) →
    Turing.MultiTapeTM.Universal.simulate d input time =
      Turing.MultiTapeTM.Universal.simulate quotient input time := by sorry
