-- Prove2me | solution 1 for cousin_semiprime_first_examples
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:16:43.042015+00:00
-- url     : https://prove2.me/submissions/80b2543f-6b4b-4b9f-854b-49acbccec3df

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution :
    IsCousinSemiprime 21 ∧ IsCousinSemiprime 77 ∧
      IsCousinSemiprime 221 ∧ IsCousinSemiprime 437 := by
  refine ⟨⟨3, by norm_num, by norm_num, by norm_num⟩,
    ⟨7, by norm_num, by norm_num, by norm_num⟩,
    ⟨13, by norm_num, by norm_num, by norm_num⟩,
    ⟨19, by norm_num, by norm_num, by norm_num⟩⟩
