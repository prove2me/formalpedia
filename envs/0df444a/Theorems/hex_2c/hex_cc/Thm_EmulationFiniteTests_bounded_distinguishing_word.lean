-- Prove2me | Theorems.hex_2c.hex_cc.Thm_EmulationFiniteTests_bounded_distinguishing_word
-- name    : EmulationFiniteTests.bounded_distinguishing_word
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T13:31:12.317576+00:00
-- url     : https://prove2.me/theorems/2ccc4ed5-c9fb-5b24-bb46-e4a5c4eccab0
-- title:
--   Finite input horizon for separating two emulation states
-- statement:
--   A deterministic state machine has $n$ states, an arbitrary input alphabet, and an output determined by the current state. Two start states can be separated by the final output of a finite input word if and only if some word with at most $n-2$ transitions separates them. The empty word observes the initial output. The bound uses truncated natural subtraction. This asks for a witness for each distinguishable pair.
-- source:
--   Exercise inspired by E. F. Moore, Gedanken-Experiments on Sequential Machines (1956), Theorem 6, pp. 145–146, https://doi.org/10.1515/9781400882618-006 . Pairwise variant with input transitions counted after the initial observation.

import Mathlib.Data.Fin.Basic

namespace EmulationFiniteTests
theorem bounded_distinguishing_word {I O : Type*} (n : Nat)
    (step : Fin n → I → Fin n) (out : Fin n → O) (p q : Fin n) :
    (∃ w : List I, out (w.foldl step p) ≠ out (w.foldl step q)) ↔
    (∃ w : List I, w.length ≤ n - 2 ∧
      out (w.foldl step p) ≠ out (w.foldl step q)) := by sorry
end EmulationFiniteTests
