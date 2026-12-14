-- Prove2me | solution 3 for Erdos406.known_examples
-- status  : ACCEPTED   (prove)
-- author  : @YannFournier
-- created : 2026-12-14T10:36:06.901116+00:00
-- url     : https://prove2.me/submissions/73abf80a-66af-4de1-bb3e-11d3f76fa683

import Mathlib

theorem solution :
    Nat.digits 3 (2 ^ 0) ⊆ [0, 1] ∧
    Nat.digits 3 (2 ^ 2) ⊆ [0, 1] ∧
    Nat.digits 3 (2 ^ 8) ⊆ [0, 1] := by
  first
    | decide
    | norm_num [List.subset_def]
    | simp [List.subset_def]
