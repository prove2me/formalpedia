-- Prove2me | solution 1 for D4TrialityDuality.sumSq_reverse_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:15:36.111688+00:00
-- url     : https://prove2.me/submissions/44590e6e-15d9-4714-b01a-e5062d1bb970

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution : ∀ xs : List Nat, sumSq xs.reverse = sumSq xs
  | [] => rfl
  | x :: xs => by
    simp only [List.reverse_cons, sumSq]
    have h1 : ∀ (ys : List Nat) (v : Nat), sumSq (ys ++ [v]) = sumSq ys + v * v := by
      intro ys v
      induction ys with
      | nil => simp [sumSq]
      | cons y ys ih => simp only [List.cons_append, sumSq, ih]; omega
    rw [h1, solution xs]
    omega
