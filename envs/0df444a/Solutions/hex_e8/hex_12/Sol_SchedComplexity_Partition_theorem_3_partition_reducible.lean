-- Prove2me | solution 1 for SchedComplexity.Partition.theorem_3_partition_reducible
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-10-31T12:08:39.803476+00:00
-- url     : https://prove2.me/submissions/b0eed27d-2a96-453d-8184-3125ad233e26

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_e9.hex_86.Def_SchedComplexity_Partition_PartitionProblem
import Definitions.hex_9f.hex_55.Def_SchedComplexity_Partition_TwoMachineModel
import Definitions.hex_90.hex_6b.Def_SchedComplexity_Partition_Languages
import Definitions.hex_ed.hex_53.Def_SchedComplexity_Partition_Constructions
import Theorems.hex_52.hex_84.Thm_SchedComplexity_Partition_partition_twoMachine_encoding_reduction
import Theorems.hex_c4.hex_3c.Thm_SchedComplexity_Partition_theorem_3a_equivalence
import Theorems.hex_c9.hex_26.Thm_SchedComplexity_Partition_theorem_3b_equivalence

open SchedComplexity.Partition

theorem solution :
    CookPvsNP.PolyReducible partitionLang cmaxLang ∧
      CookPvsNP.PolyReducible partitionLang sumWCLang := by
  rcases partition_twoMachine_encoding_reduction with ⟨⟨fA, hfA_poly, hfA⟩, ⟨fB, hfB_poly, hfB⟩⟩
  refine ⟨⟨fA, hfA_poly, fun c => ?_⟩, ⟨fB, hfB_poly, fun c => ?_⟩⟩
  · rw [← hfA c]
    constructor
    · rintro ⟨a, ha, hsol, rfl⟩
      exact ⟨a, ha, (theorem_3a_equivalence a ha).mp hsol, rfl⟩
    · rintro ⟨a, ha, hsched, rfl⟩
      exact ⟨a, ha, (theorem_3a_equivalence a ha).mpr hsched, rfl⟩
  · rw [← hfB c]
    constructor
    · rintro ⟨a, ha, hsol, rfl⟩
      exact ⟨a, ha, (theorem_3b_equivalence a ha).mp hsol, rfl⟩
    · rintro ⟨a, ha, hsched, rfl⟩
      exact ⟨a, ha, (theorem_3b_equivalence a ha).mpr hsched, rfl⟩
