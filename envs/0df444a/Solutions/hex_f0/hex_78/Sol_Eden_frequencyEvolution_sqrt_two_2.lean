-- Prove2me | solution 2 for Eden.frequencyEvolution_sqrt_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:31:04.049372+00:00
-- url     : https://prove2.me/submissions/2ff6878e-84a7-4424-9815-072723d165e8

import Definitions.hex_b3.hex_52.Def_Eden_Evolution
import Definitions.hex_df.hex_a5.Def_Eden_InvariantSets
import Definitions.hex_ff.hex_cf.Def_Eden_FrequencyEvolution
set_option autoImplicit true
noncomputable section
open Eden
theorem solution (c t : ℝ) :
    frequencyEvolution c (Real.sqrt 2) t = evolution c t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
