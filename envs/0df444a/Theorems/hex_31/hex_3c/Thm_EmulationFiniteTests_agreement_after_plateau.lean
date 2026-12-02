-- Prove2me | Theorems.hex_31.hex_3c.Thm_EmulationFiniteTests_agreement_after_plateau
-- name    : EmulationFiniteTests.agreement_after_plateau
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T13:31:12.138347+00:00
-- url     : https://prove2.me/theorems/313c45d9-eb4d-527b-9c59-ec0355ef3e11
-- title:
--   Stabilization of finite-horizon observational equivalence
-- statement:
--   Fix a deterministic state transition and an output map. Suppose that for every pair of states, agreement on all input words through length $k$ implies agreement through length $k+1$. Then every pair agreeing through length $k$ agrees on the final output of every finite word. The state set and the input and output alphabets can have arbitrary cardinality.
-- source:
--   Exercise adapted from the refinement relation in the proof of E. F. Moore, Gedanken-Experiments on Sequential Machines (1956), Theorem 6, pp. 145–146, https://doi.org/10.1515/9781400882618-006 .

import Mathlib.Data.Fin.Basic

namespace EmulationFiniteTests
theorem agreement_after_plateau {S I O : Type*}
    (step : S → I → S) (out : S → O) (k : Nat)
    (h : ∀ p q : S,
      (∀ w : List I, w.length ≤ k → out (w.foldl step p) = out (w.foldl step q)) →
      ∀ w : List I, w.length ≤ k + 1 → out (w.foldl step p) = out (w.foldl step q)) :
    ∀ p q : S,
      (∀ w : List I, w.length ≤ k → out (w.foldl step p) = out (w.foldl step q)) →
      ∀ w : List I, out (w.foldl step p) = out (w.foldl step q) := by sorry
end EmulationFiniteTests
