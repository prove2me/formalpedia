-- Prove2me | Theorems.hex_1a.hex_da.Thm_PvsNP_AddressTraceCriterion_zero_emission_via_scanned_symbols_and_overwrites
-- name    : PvsNP.AddressTraceCriterion.zero_emission_via_scanned_symbols_and_overwrites
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T05:12:48.564487+00:00
-- url     : https://prove2.me/theorems/1ada29ae-c1e1-5080-9a76-1844a51e239f
-- title:
--   Native zero emission is equivalent to scanned-symbol checks with later-overwrite responses
-- statement:
--   Fix any native descriptor, explicit input and finite clock. The native run emits zero within the clock exactly when there are trajectories for the control state, input coordinate, work-head addresses, chosen actions and scanned work symbols that satisfy the stated initial and per-tick checks, and one chosen action emits zero. For each claimed scanned symbol, if it differs from blank some earlier action must have written to that cell. For each earlier action that wrote a different symbol to that cell, there must be a strictly later write to the same cell before the read. An explicit write of blank is a write. The bounded response times appear only inside the read checks. There is no last-write pointer, full tape history or output history in the supplied trajectories.
-- source:
--   Native address replay and the verified finite overwrite criterion https://prove2.me/theorems/cf65ff44-7b45-5b5b-8d82-976eb7c8064d .

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

open Turing.MultiTapeTM.Universal

theorem PvsNP.AddressTraceCriterion.zero_emission_via_scanned_symbols_and_overwrites (d : Desc) (x : List ℕ) (T : ℕ) :
    (∃ (state : ℕ → Option ℕ) (input : ℕ → ℕ) (head : Fin d.tapes → ℕ → ℤ)
      (action : ℕ → Act) (symbol : Fin d.tapes → ℕ → Option ℕ),
      let work := fun (k : Fin d.tapes) (t : ℕ) =>
        (action t).workTapes[k.val]?.getD (none, .zero)
      let event := fun (t : ℕ) (k : Fin d.tapes) (u : ℕ) =>
        if head k t = head k u then (work k u).1 else none
      let selected := fun t : ℕ =>
        let stop : Act := ⟨.zero, [], none, none⟩
        match state t with
        | none => stop
        | some q =>
          match d.table.find? (fun entry =>
            entry.1 = ⟨q, inputSymbol x (input t), List.ofFn (fun k => symbol k t)⟩) with
          | none => stop
          | some entry => entry.2
      state 0 = some d.q₀ ∧ input 0 = 1 ∧ (∀ k, head k 0 = 0) ∧
      (∀ t < T,
        action t = selected t ∧ state (t+1) = (action t).state ∧
        input (t+1) = moveInput (input t) (inputSymbol x (input t)) (action t).inputTape ∧
        ∀ k,
          head k (t+1) = head k t +
            (match (work k t).2 with | .neg => -1 | .zero => 0 | .pos => 1) ∧
          (none ≠ symbol k t → ∃ u < t, (event t k u).isSome = true) ∧
          ∀ u < t, ∀ a : Option ℕ, event t k u = some a → a ≠ symbol k t →
            ∃ v, u < v ∧ v < t ∧ (event t k v).isSome = true) ∧
        ∃ t < T, (action t).output = some 0) ↔ 0 ∈ (simulate d x T).1 := by sorry
