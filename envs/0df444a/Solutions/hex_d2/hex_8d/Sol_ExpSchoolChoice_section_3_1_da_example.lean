-- Prove2me | solution 1 for ExpSchoolChoice.section_3_1_da_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:36:12.275356+00:00
-- url     : https://prove2.me/submissions/013b5d79-8b19-48db-bddd-e63b80a49b0e

import Definitions.hex_2e.hex_0f.Def_ExpSchoolChoice_Mechanisms
import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances
open SchoolChoice.TTC ExpSchoolChoice
set_option maxRecDepth 8192
theorem solution :
    da t2Cap t2Pref t2Pri = (fun i => some (t2MuDA i)) ∧
    (fun i => rk (t2Pref i) (t2MuDA i)) = ![2, 2, 4, 3] ∧
    IsMatching t2Cap t2MuDA ∧
    IsStable t2Cap t2Pref t2Pri t2MuDA ∧
    ¬ IsParetoEfficient t2Cap t2Pref t2MuDA ∧
    IsMatching t2Cap (t2MuDA ∘ Equiv.swap 1 3) ∧
    t2Pref 1 ((t2MuDA ∘ Equiv.swap 1 3) 1) < t2Pref 1 (t2MuDA 1) ∧
    t2Pref 3 ((t2MuDA ∘ Equiv.swap 1 3) 3) < t2Pref 3 (t2MuDA 3) ∧
    (∀ i : Fin 4, i ≠ 1 → i ≠ 3 → (t2MuDA ∘ Equiv.swap 1 3) i = t2MuDA i) ∧
    ¬ IsStable t2Cap t2Pref t2Pri (t2MuDA ∘ Equiv.swap 1 3) := by
  simp only [rmSet, Set.mem_setOf_eq, IsParetoEfficient, IsRankEfficient, IsMatching, IsStable, Blocks]
  decide +kernel
