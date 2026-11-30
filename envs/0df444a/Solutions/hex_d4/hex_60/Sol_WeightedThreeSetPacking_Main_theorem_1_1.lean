-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:06:44.517648+00:00
-- url     : https://prove2.me/submissions/db8c9507-ccfc-41c8-8d3a-61d6d5ed7c18

import Definitions.hex_3c.hex_9d.Def_WeightedThreeSetPacking_Main_Algorithm
import Theorems.hex_26.hex_a4.Thm_WeightedThreeSetPacking_Main_tongXu_polytime
import Theorems.hex_fc.hex_e8.Thm_WeightedThreeSetPacking_Main_tongXu_approx

open WeightedThreeSetPacking.Main

theorem solution :
    ∃ algorithm : Input → List (List ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeOutput algorithm) ∧
      ∀ I : Input,
        Feasible I (outputFamily (algorithm I)) ∧
        ∀ O, Optimal I O →
          totalWeight I O ≤ (4227/2500 : ℝ) * totalWeight I (outputFamily (algorithm I)) :=
  ⟨tongXuAlgorithm, tongXu_polytime, tongXu_approx⟩
