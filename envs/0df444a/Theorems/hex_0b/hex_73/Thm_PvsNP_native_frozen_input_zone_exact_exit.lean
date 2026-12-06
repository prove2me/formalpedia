-- Prove2me | Theorems.hex_0b.hex_73.Thm_PvsNP_native_frozen_input_zone_exact_exit
-- name    : PvsNP.native_frozen_input_zone_exact_exit
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T04:01:50.587236+00:00
-- url     : https://prove2.me/theorems/0b73eaec-605b-50d1-a1cc-0ea2bfc2b390
-- title:
--   A frozen input symbol authenticates the native tick that exits a homogeneous zone
-- statement:
--   Take a deterministic native descriptor and a read-only input. On an input interval every position has the same symbol. Start a virtual execution that supplies that fixed read symbol at each tick and tracks whether zero has ever been emitted. Suppose all pre-step virtual positions through a given tick stay in the interval, and the virtual state after that tick lies outside. Prove that the actual execution has the same exiting configuration and zero-emission flag. The exiting tick uses the symbol at its source position and can itself emit zero.
-- source:
--   Positive native replay with two-way input movement inside zones, exact local authentication lemma for the native descriptor model.

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

open Turing.MultiTapeTM.Universal

theorem PvsNP.native_frozen_input_zone_exact_exit (d : Desc) (word : List ℕ)
    (symbol : Option ℕ) (start : SCfg × Bool) (steps lo hi : ℕ) :
    let track := fun (tick : SCfg → SCfg × Option ℕ) (observed : SCfg × Bool) =>
      let result := tick observed.1
      (result.1, observed.2 || result.2 == some 0)
    let actual := track (step d word)
    let frozen := track (fun state => stepWith d state symbol)
    (∀ p, lo ≤ p → p ≤ hi → inputSymbol word p = symbol) →
    (∀ i < steps, let p := ((frozen^[i]) start).1.inputPos; lo ≤ p ∧ p ≤ hi) →
    (let p := ((frozen^[steps]) start).1.inputPos; p < lo ∨ hi < p) →
    let exitState := (actual^[steps]) start
    exitState = (frozen^[steps]) start ∧ (exitState.1.inputPos < lo ∨ hi < exitState.1.inputPos) := by sorry
