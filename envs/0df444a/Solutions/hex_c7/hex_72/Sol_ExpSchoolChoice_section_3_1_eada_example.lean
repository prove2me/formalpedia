-- Prove2me | solution 1 for ExpSchoolChoice.section_3_1_eada_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:36:14.989804+00:00
-- url     : https://prove2.me/submissions/976d63e4-0701-4414-b284-5b909df5d638

import Definitions.hex_2e.hex_0f.Def_ExpSchoolChoice_Mechanisms
import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances
open SchoolChoice.TTC ExpSchoolChoice
set_option maxRecDepth 8192
theorem solution :
    eada t2Cap t2Pref t2Pri = (fun i => some (t2MuEADA i)) ∧
    (fun i => rk (t2Pref i) (t2MuEADA i)) = ![1, 2, 4, 2] ∧
    IsMatching t2Cap t2MuEADA ∧
    IsParetoEfficient t2Cap t2Pref t2MuEADA := by
  simp only [rmSet, Set.mem_setOf_eq, IsParetoEfficient, IsRankEfficient, IsMatching, IsStable, Blocks]
  decide +kernel
