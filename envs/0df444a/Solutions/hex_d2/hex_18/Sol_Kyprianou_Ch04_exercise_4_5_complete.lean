-- Prove2me | solution 1 for Kyprianou.Ch04.exercise_4_5_complete
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-18T12:59:02.147898+00:00
-- url     : https://prove2.me/submissions/0c4446a0-06c4-41ba-a2b2-bbf4ff3fd6b4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_39.hex_98.Def_Kyprianou_Ch04_Exercise4_5Certification
import Theorems.hex_76.hex_5e.Thm_Kyprianou_Ch04_exercise_4_5_i_goalV2
import Theorems.hex_18.hex_b3.Thm_Kyprianou_Ch04_exercise_4_5_ii_goalV2
import Theorems.hex_93.hex_d5.Thm_Kyprianou_Ch04_exercise_4_5_iii_goalV2
import Theorems.hex_88.hex_87.Thm_Kyprianou_Ch04_exercise_4_5_iv_goalV2
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

set_option autoImplicit false
open Kyprianou.Ch04

/-- Complete original textbook Exercise 4.5: every subpart. -/
theorem solution : certificate_exercise_4_5 := by
  exact ⟨
    Kyprianou.Ch04.exercise_4_5_i_goalV2,
    Kyprianou.Ch04.exercise_4_5_ii_goalV2,
    Kyprianou.Ch04.exercise_4_5_iii_goalV2,
    Kyprianou.Ch04.exercise_4_5_iv_goalV2
  ⟩
