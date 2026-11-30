-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.compile_flow_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:04:55.731857+00:00
-- url     : https://prove2.me/submissions/fd7b86bc-9411-49c6-a172-dad20dc16f46

import Definitions.hex_b4.hex_f8.Def_CCT_PC_U5
import Theorems.hex_e0.hex_14.Thm_ChenCapacityTerminals_Exact_terminals_rooted_expansion
import Theorems.hex_0e.hex_9d.Thm_ChenCapacityTerminals_Exact_exists_lawfulWordOracle

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution
    (P : ChenCapacityTerminals.Exact.WordProgram)
    (S : List TrulySubcubicAPSP.Instr)
    (hP : ChenCapacityTerminals.Exact.HeadlineReduction P)
    (hS : ChenCapacityTerminals.Exact.FastWordFlow S) :
    ∃ T : List TrulySubcubicAPSP.Instr,
      ChenCapacityTerminals.Exact.HeadlineTime T := by
  obtain ⟨P', hP'⟩ := pcf_final terminals_rooted_expansion exists_lawfulWordOracle
  exact ChenCapacityTerminals.Exact.PCG.pcg_goal P' S hP' hS
