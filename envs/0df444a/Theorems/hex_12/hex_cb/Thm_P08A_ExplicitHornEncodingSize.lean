-- Prove2me | Theorems.hex_12.hex_cb.Thm_P08A_ExplicitHornEncodingSize
-- name    : P08A_ExplicitHornEncodingSize
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-06T17:08:36.217555+00:00
-- url     : https://prove2.me/theorems/12cb20c8-d8a8-5390-9d18-f7e899db4ed4
-- title:
--   The explicit list characterizes its graph and obeys the clause and literal bounds
-- statement:
--   For every finite input width n, output width m, and coordinate specification spec, the explicit Horn clause list SpecClauseList spec uses zero auxiliary variables and is satisfied by the input/output assignment exactly when every output coordinate equals its specified function (constant false for none, or conjunction over the selected input coordinates for some). The list has at most m(n+1) clause occurrences and at most m(3n+1) literal occurrences, counting each clause's premises and optional conclusion.
-- source:
--   P08-A research note on explicit Horn encodings of coordinatewise conjunction functions.

import Definitions.hex_7f.hex_7f.Def_P08A_HornProjectionSize

theorem P08A_ExplicitHornEncodingSize {n m : Nat} (spec : Fin m → Option (Finset (Fin n))) : (∀ x y, (P08A.CNFSat {c | c ∈ P08A.SpecClauseList spec} (P08A.Assign x y (@P08A.ZeroAux n m)) ↔ ∀ j, y j = P08A.SpecValue (spec j) x)) ∧ (P08A.SpecClauseList spec).length ≤ m * (n + 1) ∧ ((P08A.SpecClauseList spec).map P08A.ClauseLiteralCount).sum ≤ m * (3 * n + 1) := by sorry
